#!/usr/bin/env python3
"""Local negative control: ask the real CQ for a wrong tag in a disposable EL0 adapter."""
import argparse
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from verification.aid_core import build_object, cargo_env, example_module, snapshot
from verification.el0 import MARKER, aidctl, install_probe, source_stamp
from verification.ipc_elf import check_elf, extract_init
from verification.live import prepare


def check_failure(report):
    data = report['data']
    if (report['command'] != 'run' or report['status'] != 'fail' or report['exit_code'] != 1
            or data['timed_out'] or data['exit_code'] != 0
            or data['done'] != {'status': 'init-failed', 'code': '1'}):
        raise ValueError('expected an orderly guest shutdown with exactly one failed init check')
    log = data['log']
    required = [
        f'@aid:user name=init text="{MARKER}"',
        '@aid:user name=init text="AID live FAIL n=1 CQ tag"',
        '@aid:user name=init text="ПРОВАЛ: AID live SQ/CQ"',
        '@aid:init exit=1',
        '@aid:done status=init-failed code=1',
    ]
    if any(log.count(line) != 1 for line in required):
        raise ValueError('wrong failure event')
    if [log.index(line) for line in required] != sorted(log.index(line) for line in required):
        raise ValueError('failure events out of order')
    if any(s.startswith('@aid:user name=init text="AID live SQ/CQ n=') for s in log):
        raise ValueError('negative guest emitted a success marker')
    summaries = [line for line in log if re.match(
        r'^@aid:user name=init text="проверки: пройдено [1-9][0-9]*, провалено 1;', line)]
    if len(summaries) != 1:
        raise ValueError('wrong failing check count')
    if [f['code'] for f in report['findings'] if f['severity'] == 'error'] != ['AID-RUN-0005']:
        raise ValueError('unexpected aidctl finding')
    for prefix, fields in [('@aid:objs ', ['rings=0', 'polls=0']),
                           ('@aid:pools ', ['user_leaked=0', 'root_used=0'])]:
        lines = [s for s in log if s.startswith(prefix)]
        if len(lines) != 1 or not set(fields).issubset(lines[0].split()):
            raise ValueError('resources leaked on negative path')
    return required


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path)
    parser.add_argument('--rust', action='store_true', help='use the built Rust front end')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='aid-negative-') as tmp:
        work = Path(tmp)
        core = snapshot(args.repository, work)
        original_stamp = source_stamp(core)
        ipc = build_object(work, 'ipc', 'aarch64', 2, rust=args.rust)
        client = prepare(example_module, rust=args.rust)
        install_probe(core, ipc, client)
        source = core / 'user/init/src/aid_live.rs'
        text = source.read_text(encoding='utf-8')
        original = 'user_data: tag(self.head),'
        if text.count(original) != 1:
            raise ValueError('negative control no longer matches the adapter')
        source.write_text(text.replace(original, 'user_data: tag(self.head) ^ 1,'), encoding='utf-8')
        env = cargo_env()
        aidctl(core, env, 'build', '--release', '--level', 'a0')
        package = core / 'target/aid/boot-release.pkg'
        init = extract_init(package.read_bytes())
        check_elf(init, linked=True, client=client.code)
        report = aidctl(core, env, 'run', '--release', '--level', 'a0', '--cpu', 'cortex-a53',
                        '--smp', '1', '--timeout', '300', expected_exit=1)
        if init != extract_init(package.read_bytes()):
            raise ValueError('negative client image changed before boot')
        for line in check_failure(report):
            print(line)
        if source_stamp(core) != original_stamp:
            raise ValueError('unexpected change to AID Core sources')
        print('PASS negative live control: only the expected tag failed, cleanup confirmed')


if __name__ == '__main__':
    main()
