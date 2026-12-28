#!/usr/bin/env python3
"""Exercise an incorrect tag or local CQ head in a disposable EL0 adapter."""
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


def check_failure(report, *, bad_head=False):
    data = report['data']
    if (
        report['command'] != 'run'
        or report['status'] != 'fail'
        or report['exit_code'] != 1
        or data['timed_out']
        or data['exit_code'] != 0
        or data['done'] != {'status': 'init-failed', 'code': '1'}
    ):
        raise ValueError('expected an orderly guest shutdown with exactly one failed init check')
    log = data['log']
    reason = '8 CQ probe distance' if bad_head else '1 CQ tag'
    prefix_events = (
        [
            f'@aid:user name=init text="AID live SQ/CQ n={n} sq={count} cq={count} '
            f'cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end={count}"'
            for n, count in ((1, 8), (2, 10), (4, 14))
        ]
        if bad_head
        else []
    )
    required = [
        f'@aid:user name=init text="{MARKER}"',
        *prefix_events,
        f'@aid:user name=init text="AID live FAIL n={reason}"',
        '@aid:user name=init text="ПРОВАЛ: AID live SQ/CQ"',
        '@aid:init exit=1',
        '@aid:done status=init-failed code=1',
    ]
    if any(log.count(line) != 1 for line in required):
        raise ValueError('wrong failure event')
    if [log.index(line) for line in required] != sorted(log.index(line) for line in required):
        raise ValueError('failure events out of order')
    events = [s for s in log if s.startswith('@aid:user ') and ' text="AID live SQ/CQ' in s]
    if events != prefix_events or any(
        s.startswith('@aid:user ') and (' text="AID modular' in s or ' text="AID fixed' in s) for s in log
    ):
        raise ValueError('unexpected success marker in negative guest')
    if sum(s.startswith('@aid:user ') and ' text="AID live FAIL' in s for s in log) != 1:
        raise ValueError('unexpected additional live failure')
    summaries = [
        line
        for line in log
        if re.match(r'^@aid:user name=init text="проверки: пройдено [1-9][0-9]*, провалено 1;', line)
    ]
    if len(summaries) != 1:
        raise ValueError('wrong failing check count')
    if [f['code'] for f in report['findings'] if f['severity'] == 'error'] != ['AID-RUN-0005']:
        raise ValueError('unexpected aidctl finding')
    for prefix, fields in [
        ('@aid:objs ', ['rings=0', 'polls=0']),
        ('@aid:pools ', ['user_leaked=0', 'root_used=0']),
    ]:
        lines = [s for s in log if s.startswith(prefix)]
        if len(lines) != 1 or not log.index(required[-3]) < log.index(lines[0]) < log.index(required[-1]):
            raise ValueError('missing or misplaced cleanup counters')
        if any(
            [word for word in lines[0].split() if word.startswith(f.split('=')[0] + '=')] != [f]
            for f in fields
        ):
            raise ValueError('resources leaked on negative path')
    return required


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path)
    parser.add_argument('--rust', action='store_true', help='use the built Rust front end')
    parser.add_argument('--modular', action='store_true', help='use the modular client')
    parser.add_argument(
        '--bad-head', action='store_true', help='pass a wrong head to observe_cq on an empty CQ'
    )
    args = parser.parse_args()
    if args.bad_head and not args.modular:
        parser.error('--bad-head requires --modular')
    with tempfile.TemporaryDirectory(prefix='aid-negative-') as tmp:
        work = Path(tmp)
        core = snapshot(args.repository, work)
        original_stamp = source_stamp(core)
        ipc = build_object(work, 'ipc', 'aarch64', 2, rust=args.rust)
        client = prepare(example_module, rust=args.rust, modular=args.modular)
        install_probe(core, ipc, client)
        source = core / 'user/init/src/aid_live.rs'
        text = source.read_text(encoding='utf-8')
        if args.bad_head:
            original = 'aid::observe_cq(self.word(ring::CQ_TAIL).as_ptr(), self.head)'
            changed = original.replace('self.head)', 'self.head.wrapping_add(1))')
        else:
            original = 'user_data: tag(self.head),'
            changed = 'user_data: tag(self.head) ^ 1,'
        if text.count(original) != 1:
            raise ValueError('negative control no longer matches the adapter')
        source.write_text(text.replace(original, changed), encoding='utf-8')
        env = cargo_env()
        aidctl(core, env, 'build', '--release', '--level', 'a0')
        package = core / 'target/aid/boot-release.pkg'
        init = extract_init(package.read_bytes())
        check_elf(init, linked=True, client=client.code)
        report = aidctl(
            core,
            env,
            'run',
            '--release',
            '--level',
            'a0',
            '--cpu',
            'cortex-a53',
            '--smp',
            '1',
            '--timeout',
            '300',
            expected_exit=1,
        )
        if init != extract_init(package.read_bytes()):
            raise ValueError('negative client image changed before boot')
        required = check_failure(report, bad_head=args.bad_head)
        for line in report['data']['log']:
            if line in required or line.startswith(('@aid:objs ', '@aid:pools ')):
                print(line)
        if source_stamp(core) != original_stamp:
            raise ValueError('unexpected change to AID Core sources')
        field = 'CQ distance' if args.bad_head else 'tag'
        print(f'PASS negative live control: only the expected {field} failed, cleanup confirmed')


if __name__ == '__main__':
    main()
