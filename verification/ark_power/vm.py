"""Launch exactly one throwaway QEMU instance per cut or recovery."""

import os
from select import select
from struct import Struct
import subprocess
from tempfile import TemporaryFile
from time import monotonic

from objectinfo import require

PAGE = 512
BANK = 12 * PAGE
SENTINEL = bytes([0xA7]) * PAGE
HEADER = Struct('<4sI')
READ = 256
TIMEOUT = 25
QEMU = 'qemu-system-aarch64'
ARGS = (
    '-nodefaults',
    '-no-user-config',
    '-no-reboot',
    '-machine',
    'virt',
    '-cpu',
    'cortex-a53',
    '-accel',
    'tcg,thread=single',
    '-smp',
    '1',
    '-m',
    '128M',
    '-display',
    'none',
    '-nic',
    'none',
    '-monitor',
    'none',
    '-serial',
    'stdio',
    '-global',
    'virtio-mmio.force-legacy=false',
    '-drive',
    'id=test,file=test.raw,format=raw,if=none,cache=writeback',
    '-device',
    'virtio-blk-device,drive=test',
    '-device',
    'loader,file=command.bin,addr=0x44000000,force-raw=on',
    '-kernel',
    'guest.elf',
)


def packet(proc):
    end = monotonic() + TIMEOUT
    pipe = proc.stdout.fileno()

    def exact(n):
        data = bytearray()
        while len(data) < n:
            left = end - monotonic()
            if left <= 0 or not select([pipe], [], [], left)[0]:
                raise TimeoutError(f'no guest result within {TIMEOUT}s')
            chunk = os.read(pipe, n - len(data))
            require(chunk, 'guest closed serial output early')
            data.extend(chunk)
        return bytes(data)

    kind, length = HEADER.unpack(exact(HEADER.size))
    require(length in (4, 944, 2056), f'bad guest frame {kind!r}, {length}')
    payload = exact(length)
    if kind == b'FAIL':
        code = int.from_bytes(payload, 'little')
        raise ValueError(
            f'guest check failed in {"disk.c" if code < 20000 else "snapshot.c"}:{code % 10000}'
        )
    return kind, payload


def boot(folder, image, mode=READ, payload=b''):
    require(len(image) == 2 * BANK and (mode == READ or 0 <= mode <= 17), 'invalid boot plan')
    require(len(payload) == (0 if mode == READ else 2048), 'reader must not see the next payload')
    disk = folder / 'test.raw'
    disk.write_bytes(SENTINEL + image + SENTINEL)
    (folder / 'command.bin').write_bytes(mode.to_bytes(8, 'little') + payload)
    with (
        TemporaryFile() as logs,
        subprocess.Popen(
            [QEMU, *ARGS],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=logs,
            cwd=folder,
        ) as proc,
    ):
        try:
            kind, body = packet(proc)
            require(kind == (b'READ' if mode == READ else b'CUT!'), 'unexpected guest result')
            require(proc.poll() is None, 'guest stopped before the cut')
        except Exception as e:
            logs.seek(0)
            raise RuntimeError(f'{e}. QEMU: {logs.read(480)!r}') from e
        finally:
            # There is no guest shutdown or host command to flush the image.
            proc.kill()
            proc.wait(timeout=TIMEOUT)
        require(proc.returncode == -9 and not proc.stdout.read(1), 'invalid cut or trailing serial bytes')
        logs.seek(0)
        require(not logs.read(1), 'unexpected QEMU diagnostic')
    seen = disk.read_bytes()
    require(len(seen) == 26 * PAGE and seen[:PAGE] == seen[-PAGE:] == SENTINEL, 'partition fence changed')
    if mode == READ:
        require(seen[PAGE:-PAGE] == image, 'recovery changed disk')
    return body, seen[PAGE:-PAGE]
