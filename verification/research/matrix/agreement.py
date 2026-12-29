"""Both parsers must agree on every exposed word of the finite reference."""

import json
from pathlib import Path
import subprocess

from syntax import AidError

from .law import specialize

ROOT = Path(__file__).resolve().parents[3]
SPEC = ROOT / 'target/release/examples/matrix-spec'


class Rejected(ValueError):
    def __init__(self, code, message, **detail):
        self.code = code
        self.detail = detail
        self.message = message
        super().__init__(f'{code}: {message}')


def rust_spec(source, executable=SPEC):
    if not executable.is_file():
        raise Rejected('M10', 'build matrix-spec and aidc-rs first with --features research-matrix')
    proc = subprocess.run([executable, '-'], input=source.encode('utf-8'), capture_output=True, timeout=30)
    if proc.returncode == 0 and proc.stdout and not proc.stderr:
        return proc.stdout.decode('ascii'), None
    if proc.returncode == 1 and not proc.stdout:
        data = json.loads(proc.stderr)
        return None, (data['code'], data['line'], data['column'])
    raise Rejected('M10', 'independent reference unavailable')


def agree(source):
    try:
        spec = specialize(source)
    except AidError as ex:
        # Keep the original refusal and its location. No solver is invoked.
        if len(source.encode('utf-8')) <= 65536:
            _, failure = rust_spec(source)
            if failure != (ex.code, ex.token.line, ex.token.col):
                raise Rejected(
                    'M10',
                    'frontends disagree on refusal',
                    python=(ex.code, ex.token.line, ex.token.col),
                    rust=failure,
                ) from ex
        raise
    reference, error = rust_spec(source)
    if error or reference != spec.canonical():
        raise Rejected('M10', 'the two expanded laws differ', rust=error)
    return spec
