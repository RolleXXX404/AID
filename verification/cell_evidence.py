"""Replay the contradiction on one input field and all token edits of the ticket model."""

import sys

from objectinfo import require
from proof_profile import Session
from syntax import AidError
from verification.frontend import ROOT, OUT
from verification.rust_frontend import Corpus, token_changes

sys.path.insert(0, str(ROOT / 'tests'))
from test_cell_evidence import cases, TICKETS


def check():
    corpus = Corpus()
    for source, expected in cases():
        try:
            corpus.record(source)
        except AidError as ex:
            require(ex.code == expected, str(ex))
        else:
            require(expected == 'OK', f'missed {expected}')
    original = corpus.cases[0][1]
    require(original != TICKETS, 'missing edited ticket guard')
    print('PASS directed cases', len(corpus.cases), dict(corpus.codes), flush=True)
    count = hits = 0
    for text in token_changes(TICKETS, ('', '0', '@'), keep_identity=True):
        count += 1
        if text == original:
            hits += 1
            corpus.record(text)
        else:
            corpus.add(text)
    require(count > 0 and hits == 1, 'completion edit must be present exactly once')
    print(
        'PASS ticket edits', count, 'changed completion guard accepted by the independent CFG', flush=True
    )
    for profile in ('debug', 'release'):
        corpus.compare(OUT / profile / 'examples/check_corpus', batch_size=256)


if __name__ == '__main__':
    with Session():
        check()
