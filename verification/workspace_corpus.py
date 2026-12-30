"""Differential parser controls for workspace names, effects and projections."""

from verification.rust_frontend import Corpus, OUT, token_changes
from test_workspaces import FP, MOD, W


def main():
    samples = [
        W + ' proc f(w:edit W)->u32 uses[read(w),write(w)] { w.dst[0]=w.src[1];return 0; }',
        'workspace W { a:buffer<u64,2>; b:buffer<u32,2>;}internal proc f(v:edit W)->u32 uses[read(v),write(v)]{v.a[0]=42;return 0;} proc g(a:u32,w:edit W)->u32 uses[read(w),write(w)]{return f(&mut w);}',
        MOD,
        FP.replace('0..8', '0..1'),
    ]
    corpus = Corpus()
    for sample in samples:
        for text in dict.fromkeys(
            token_changes(sample, ('', '_', '0', 'W', 'w', 'a', 'edit', 'loan', 'workspace', '.', ':', '+'))
        ):
            corpus.add(text)
    print('one token at a time', len(corpus.cases), dict(corpus.codes), flush=True)
    for mode in ('debug', 'release'):
        corpus.compare(OUT / mode / 'examples/check_corpus')


if __name__ == '__main__':
    main()
