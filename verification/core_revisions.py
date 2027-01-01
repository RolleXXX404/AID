"""Local AID Core objects reviewed by the guest and ABI harnesses."""

import os
from pathlib import Path
import subprocess
from types import MappingProxyType

REVISION = '029271e23f08f4e0363bcae946bce5f2f9e3bf10'
NOTIFICATION_REVISION = '23f58dc7bab433789ab8364e723eaa1bc5b9d025'
PINS = MappingProxyType({revision[:7]: revision for revision in (REVISION, NOTIFICATION_REVISION)})


def report_path(selection):
    """Portable example paths, independent of the actual checkout names."""
    return '../aid-core-current' if selection == NOTIFICATION_REVISION[:7] else '../aid-core'


def local_object(repository: Path, revision: str, *, archive: Path | None = None):
    """Only inspect or export a complete, explicitly pinned local Git object."""
    if revision not in PINS.values():
        raise ValueError('unsupported local aid-core revision')
    git = ['git', '--no-replace-objects', '-C', repository.resolve()]
    operation = (
        ['cat-file', '-t']
        if archive is None
        else ['archive', '--format=tar', f'--output={archive.resolve()}']
    )
    env = dict(os.environ, GIT_ALLOW_PROTOCOL='file', GIT_NO_LAZY_FETCH='1', GIT_TERMINAL_PROMPT='0')
    try:
        result = subprocess.run(
            [*git, *operation, revision], env=env, check=True, capture_output=True, timeout=90
        )
    except (OSError, subprocess.SubprocessError) as error:
        raise ValueError(
            f'Cannot read aid-core {revision} from {repository}. '
            'Use a local repository containing the selected commit.'
        ) from error
    if archive is None and result.stdout.strip() != b'commit':
        raise ValueError(f'not a local aid-core commit: {revision}')
