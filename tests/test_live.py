"""Contract checks for the real AID Core client, not the host queue model."""
from pathlib import Path
import tempfile
import unittest

from verification.aid_core import example_module
from verification.el0 import MARKER, install_probe
from verification.live import FIXED, FIXED_EVENT, check_client_code, check_log, check_protocol, prepare


def trace(*, rollover=False):
    log = [f'@aid:user name=init text="{MARKER}"']
    for n, count, distance in ((1, 8, 1), (2, 10, 2), (4, 14, 4), (8, 4125, 30),
                               (16, 38, 16), (32, 70, 32), (64, 134, 64),
                               (128, 262, 128), (256, 518, 256)):
        start = 2**32 - distance if rollover else 0
        end = (start + count) % 2**32
        detail = ('retain=5 full=2 wake=3 reverse=2 stream=4096' if n == 8
                  else 'retain=4 full=2 wake=0 reverse=0 stream=0')
        log.append(f'@aid:user name=init text="AID live SQ/CQ n={n} sq={count} cq={count} '
                   f'cancel=2 {detail} start={start} end={end}"')
    return log + [
        '@aid:pools live=1 root_used=0 objs=0 user_leaked=0',
        '@aid:objs channels=0 timers=0 rings=0 sleeps=0 polls=0',
        '@aid:init exit=0',
        '@aid:done status=ok',
    ]


class LiveReportTests(unittest.TestCase):
    def test_modular_poll_counts_both_paths_and_preserves_order(self):
        for fixed in (False, True):
            for seeded in (False, True):
                original = trace(rollover=seeded)
                options = dict(rollover=seeded, specialized=fixed, modular=True)
                extra = [FIXED_EVENT] if fixed else []
                for calls in (4, 17, 601):
                    probe = (
                        f'@aid:user name=init text="AID modular n=8 calls={calls} '
                        f'ready=3 exhausted={calls - 3}"'
                    )
                    log = original[:4] + [probe] + extra + original[4:]
                    count, _, evidence = check_log(log, MARKER, **options)
                    self.assertEqual(count, 5179)
                    self.assertEqual(evidence[3 : 4 + len(extra)], [probe] + extra)
                    with self.assertRaisesRegex(ValueError, 'unexpected modular'):
                        check_log(log, MARKER, rollover=seeded, specialized=fixed)
                    for bad in (
                        original[:4] + extra + original[4:],
                        log + [probe],
                        original[:3] + [probe] + original[3:4] + extra + original[4:],
                        original[:4] + extra + original[4:5] + [probe] + original[5:],
                    ):
                        with self.assertRaisesRegex(ValueError, 'modular'):
                            check_log(bad, MARKER, **options)
                    if fixed:
                        with self.assertRaisesRegex(ValueError, 'modular'):
                            check_log(original[:4] + extra + [probe] + original[4:], MARKER, **options)
                    for old, new in (
                        ('name=init', 'name=echo'),
                        ('n=8', 'n=4'),
                        ('ready=3', 'ready=2'),
                        (f'calls={calls}', 'calls=602'),
                        (f'exhausted={calls - 3}', 'exhausted=0'),
                        (f'exhausted={calls - 3}', f'exhausted={calls - 2}'),
                    ):
                        with self.subTest(old=old, new=new), self.assertRaisesRegex(ValueError, 'modular'):
                            check_log(log[:4] + [probe.replace(old, new)] + log[5:], MARKER, **options)

    def test_require_exact_fixed_abi_marker_before_the_eight_entry_result(self):
        for rollover in (False, True):
            ordinary = trace(rollover=rollover)
            fixed = ordinary[:4] + [FIXED_EVENT] + ordinary[4:]
            result = check_log(fixed, MARKER, specialized=True, rollover=rollover)
            self.assertEqual(result[:2], (5179, 3))
            self.assertIn(FIXED_EVENT, result[2])
            mirror = '[init] AID fixed n=8 sq_checks=4129 cq_checks=4130'
            with_mirror = fixed[:4] + [mirror] + fixed[4:]
            self.assertEqual(check_log(with_mirror, MARKER, specialized=True, rollover=rollover), result)
            with self.assertRaisesRegex(ValueError, 'unexpected specialized'):
                check_log(fixed, MARKER, rollover=rollover)
            for bad in (ordinary, fixed + [FIXED_EVENT],
                        ordinary[:4] + [mirror] + ordinary[4:],
                        [s.replace('name=init text="AID fixed', 'name=other text="AID fixed') for s in fixed],
                        ordinary[:3] + [FIXED_EVENT] + ordinary[3:],
                        [s.replace('4129', '4128') for s in fixed],
                        [s.replace('4130', '4129') for s in fixed],
                        [s.replace('fixed n=8', 'fixed n=4') for s in fixed]):
                with self.assertRaisesRegex(ValueError, 'specialization'):
                    check_log(bad, MARKER, specialized=True, rollover=rollover)

    def test_summary(self):
        count, wakes, evidence = check_log(trace(), MARKER)
        self.assertEqual((count, wakes), (5179, 3))
        self.assertEqual(len(evidence), 11)

    def test_seeded_and_zero_origin_runs_are_distinct(self):
        seeded = trace(rollover=True)
        self.assertEqual(check_log(seeded, MARKER, rollover=True)[:2], (5179, 3))
        for log, seeded_run in ((seeded, False), (trace(), True)):
            with self.assertRaisesRegex(ValueError, 'cursor'):
                check_log(log, MARKER, rollover=seeded_run)
        for i in range(1, 10):
            bad = seeded.copy()
            bad[i] = bad[i].split(' end=')[0] + ' end=0"'
            with self.subTest(row=i), self.assertRaisesRegex(ValueError, 'cursor'):
                check_log(bad, MARKER, rollover=True)

    def test_each_event_is_required(self):
        log = trace()
        for i in range(len(log)):
            with self.subTest(i=i), self.assertRaises(ValueError):
                check_log(log[:i] + log[i+1:], MARKER)

    def test_wrong_origin_reordered_duplicate_or_guest_failure(self):
        for action in ('origin', 'order', 'duplicate', 'failure'):
            log = trace()
            if action == 'origin':
                log[1] = log[1].replace('name=init', 'name=echo')
            if action == 'order':
                log[1], log[2] = log[2], log[1]
            if action == 'duplicate':
                log.insert(2, log[1])
            if action == 'failure':
                log.insert(4,'@aid:user name=init text="AID live FAIL n=8 CQ count"')
            with self.subTest(action=action), self.assertRaises(ValueError):
                check_log(log, MARKER)

    def test_short_stream_or_bad_accounting(self):
        for field in (
            'sq=4125',
            'cq=4125',
            'cancel=2',
            'retain=5',
            'full=2',
            'wake=3',
            'reverse=2',
            'stream=4096',
        ):
            log = trace()
            log[4] = log[4].replace(field, field.split('=')[0] + '=0')
            with self.subTest(field=field), self.assertRaises(ValueError):
                check_log(log, MARKER)

    def test_cleanup_required(self):
        for index, field in ((-4, 'user_leaked'), (-4, 'root_used'), (-3, 'rings'), (-3, 'polls')):
            for corrupt in (f'{field}=1', f'{field}=0 {field}=2'):
                log = trace()
                log[index] = log[index].replace(f'{field}=0', corrupt)
                with self.subTest(corrupt=corrupt), self.assertRaisesRegex(ValueError, 'cleanup'):
                    check_log(log, MARKER)


class LiveBuildTests(unittest.TestCase):
    def test_modular_client_uses_only_reviewed_specializations(self):
        old = prepare(example_module)
        for fixed in (False, True):
            client = prepare(example_module, modular=True, specialized=fixed)
            self.assertTrue(client.modular)
            self.assertEqual(len(client.code), 8 + 2 * fixed)
            self.assertEqual(sum(map(len, client.code.values())), 396 + 72 * fixed)
            self.assertEqual(len(client.code['observe_cq']), 72)
            for symbol in old.code:
                self.assertEqual(client.code[symbol], old.code[symbol])
            self.assertEqual(client.bindings['observe'].count('// ensures '), 9)
            self.assertIn('pub fn observe_cq(', client.bindings['observe'])
            self.assertNotIn('pub fn aidm_', client.bindings['observe'])
            with self.assertRaisesRegex(ValueError, 'unexpected'):
                check_client_code(client.code, specialized=fixed)
            with self.assertRaisesRegex(ValueError, 'unreviewed'):
                check_client_code(dict(client.code, observe_cq=b'changed'), modular=True, specialized=fixed)
        for name, old_path in [('notify', 'contracts/sq'), ('completion', 'contracts/cq')]:
            with self.assertRaisesRegex(ValueError, 'fixed layout'):
                check_protocol(name, example_module(old_path, 'aarch64')[1], modular=True)

    def test_weaker_observer_contract_cannot_enter_the_guest(self):
        from check import compile_source
        def altered(name, target):
            src, module = example_module(name, target)
            if name == 'systems/observe':
                changed = src.replace('reads(tail) <= ATTEMPTS','reads(tail) <= 5')
                self.assertNotEqual(src,changed)
                weaker = compile_source(changed,target)
                self.assertEqual(module.ir,weaker.ir)
                return changed, weaker
            return src,module
        with self.assertRaisesRegex(ValueError,'no unique reviewed'):
            prepare(altered,modular=True)

    def test_require_the_typed_layout_and_all_clauses(self):
        from check import compile_source
        for name, contract in (('notify','sq'), ('completion','cq')):
            with self.assertRaisesRegex(ValueError, 'record'):
                check_protocol(name, example_module(name,'aarch64')[1])
            source, module = example_module(f'contracts/{contract}', 'aarch64')
            check_protocol(name,module)
            partial = source[:source.index('ensures')] + source[source.index('] {')+2:]
            with self.assertRaisesRegex(ValueError, 'obligations'):
                check_protocol(name,compile_source(partial))
            changed = source.replace('user_data','other')
            with self.assertRaisesRegex(ValueError, 'record'):
                check_protocol(name,compile_source(changed))

    def test_fixed_functions_are_separate_and_checked(self):
        client = prepare(example_module, specialized=True)
        self.assertEqual(len(client.code), 9)
        self.assertTrue(client.specialized)
        self.assertEqual(sum(len(client.code[s]) for s in FIXED), 72)
        check_client_code(client.code, specialized=True)
        with self.assertRaisesRegex(ValueError, 'unexpected'):
            check_client_code(client.code)
        with self.assertRaisesRegex(ValueError, 'unreviewed'):
            check_client_code({**client.code, FIXED[0]: b'changed'}, specialized=True)
        with self.assertRaisesRegex(ValueError, 'unexpected'):
            check_client_code({k: v for k, v in client.code.items() if k != FIXED[1]}, specialized=True)
    def test_guest_has_only_client_functions(self):
        live = prepare(example_module)
        self.assertEqual(set(live.code), {'sq_space','sq_offset','cq_offset','need_wakeup',
                                         'distance','post_notify','accept_cqe'})
        self.assertNotIn('post_completion', live.bindings['queue'])
        self.assertNotIn('cq_space', live.bindings['queue'])
        self.assertIn('pub struct Aid_NotifySqe',live.bindings['notify'])
        self.assertIn('-> Aid_CqeResult',live.bindings['completion'])
        self.assertEqual(sum(text.count('// ensures ') for text in live.bindings.values()),14)
        self.assertNotIn('post_completion'.encode(), live.objects['queue'])
        with self.assertRaisesRegex(ValueError, 'unreviewed'):
            check_client_code(dict(live.code, distance=b'changed'))
        with self.assertRaisesRegex(ValueError, 'unexpected'):
            check_client_code(dict(live.code, post_completion=b'host'))
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            src = root / 'user/init/src'
            src.mkdir(parents=True)
            main = src / 'main.rs'
            main.write_text('mod extended;\n    extended::test(&mut t, log, clock, proc_h, ctl_h, main_core);')
            dec = root / 'ipc.o'
            dec.write_bytes(b'ipc')
            install_probe(root, dec, live)
            self.assertIn('aid_live::test(', main.read_text())
            self.assertEqual((src/'one_shot.rs').read_bytes(),
                             (Path(__file__).resolve().parents[1]/'verification/core/one_shot.rs').read_bytes())
            self.assertEqual({p.stem for p in (src/'aid_live').glob('*.rs')}, set(live.bindings))
            self.assertFalse((root/'kernel').exists())

    def test_adapter_refuses_to_edit_a_git_checkout(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            (folder / '.git').mkdir()
            with self.assertRaisesRegex(ValueError, 'disposable'):
                install_probe(folder, folder / 'ignored')
            self.assertFalse((folder / 'user').exists())


class NegativeLiveTests(unittest.TestCase):
    @staticmethod
    def failure():
        return dict(command='run', status='fail', exit_code=1,
                    findings=[dict(severity='error',code='AID-RUN-0005')],
                    data=dict(timed_out=False, exit_code=0,
                              done=dict(status='init-failed',code='1'), log=[
            f'@aid:user name=init text="{MARKER}"',
            '@aid:user name=init text="AID live FAIL n=1 CQ tag"',
            '@aid:user name=init text="ПРОВАЛ: AID live SQ/CQ"',
            '@aid:user name=init text="проверки: пройдено 595, провалено 1; дескрипторов 242"',
            '@aid:pools live=1 root_used=0 user_leaked=0',
            '@aid:objs rings=0 polls=0',
            '@aid:init exit=1', '@aid:done status=init-failed code=1'
        ]))

    def test_only_exact_guest_failure_counts_as_control(self):
        from verification.live_control import check_failure
        self.assertEqual(len(check_failure(self.failure())),5)
        for key in ('success','timeout','extra','unrelated','leak','unexpected marker'):
            report = self.failure()
            if key == 'success':
                report['exit_code'] = 0
            elif key == 'timeout':
                report['data']['timed_out'] = True
            elif key == 'extra':
                report['findings'].append(dict(severity='error',code='OTHER'))
            elif key == 'unrelated':
                report['data']['log'][1] = 'other failure'
            elif key == 'leak':
                report['data']['log'][5] = '@aid:objs rings=1 polls=0'
            else:
                report['data']['log'].insert(2, trace()[1])
            with self.subTest(case=key), self.assertRaises(ValueError):
                check_failure(report)

    def test_bad_head_requires_three_completed_rings_and_exact_failure(self):
        from verification.live_control import check_failure

        report = self.failure()
        log = report['data']['log']
        log[1] = '@aid:user name=init text="AID live FAIL n=8 CQ probe distance"'
        log[1:1] = trace()[1:4]
        self.assertEqual(len(check_failure(report, bad_head=True)), 8)
        with self.assertRaises(ValueError):
            check_failure(report)
        for bad in (
            log[:3] + log[4:],
            log + [trace()[4]],
            log + [FIXED_EVENT],
            log + [log[4].replace('distance', 'other')],
            [s.replace('rings=0', 'rings=0 rings=1') for s in log],
        ):
            with self.assertRaises(ValueError):
                check_failure({**report, 'data':{**report['data'],'log':bad}},bad_head=True)
