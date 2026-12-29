"""Only read the known OnAir sources and vectors. Build all objects locally."""

from verification.proof_cases import reader

MANIFEST = 'f8f992915eef2947372261b3ce764ff32e9197dda699c2fffaea58cf59fae606'


def case(folder):
    return reader(folder, MANIFEST)
