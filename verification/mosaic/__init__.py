"""Read the optional Mosaic fixture only after verifying its original hashes."""

from verification.proof_cases import reader

MANIFEST = 'a07870736d50625706b9bc443ec79d11f429b3ed40fb6381018794d6dd7e61a5'


def case(folder):
    return reader(folder, MANIFEST)
