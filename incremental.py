"""Small process-local object cache for trusted AID source. No file or network store."""
from __future__ import annotations

import base64
from collections import OrderedDict
from dataclasses import dataclass
from hashlib import sha256
import json
from threading import Lock

import aidllvm
import audit
from check import compile_source
from diagnostics import diagnostic
from syntax import AidError


@dataclass(frozen=True)
class Product:
    data: bytes
    symbols: tuple[str, ...]
    reused: bool


class ObjectSession:
    """Recheck every input. Reuse only code generation for an identical backend input."""

    def __init__(self, *, max_entries=64, max_bytes=8 << 20):
        if any(type(n) is not int or n < 0 for n in (max_entries, max_bytes)):
            raise ValueError('cache limits must be nonnegative integers')
        self._limits = max_entries, max_bytes
        self._items = OrderedDict()
        self._bytes = 0
        self._lock = Lock()

    def clear(self):
        with self._lock:
            self._items.clear()
            self._bytes = 0

    def compile(self, source: str, target='aarch64', opt=2, *, pic=False, closed=False,
                fuse_guards=True, simd=None, loops='expand', no_builtins=False) -> Product:
        # Validate flags even on hits. In Python False and 0 compare equal.
        if type(source) is not str or type(target) is not str:
            raise ValueError('expected a source string and target name')
        if type(opt) is not int or opt not in range(4):
            raise ValueError('optimization level must be an integer from 0 to 3')
        if type(pic) is not bool or type(closed) is not bool:
            raise ValueError('pic and closed must be booleans')
        if type(no_builtins) is not bool:
            raise ValueError('no_builtins must be a boolean')
        if target == 'wasm32' and (pic or closed):
            raise ValueError('pic and closed require an ELF target')
        selected = aidllvm.resolve_simd(target, simd)
        module = compile_source(source, target, fuse_guards=fuse_guards,loops=loops)
        ir = module.llvm_ir(simd=selected is not None,loops=loops)  # Recheck even on hits.
        # Compare the full IR, never a caller-provided digest or a pathname.
        # The loaded LLVM instance and compiler code are fixed for this process.
        key = (ir, target, aidllvm.target_profile(target, selected), opt, pic, selected, loops, no_builtins)
        with self._lock:
            item = self._items.get(key)
            if item is None:
                obj = aidllvm.emit(ir, target, 'obj', opt, pic=pic, simd=selected, no_builtins=no_builtins)
            else:
                obj, _ = item
            if closed:
                audit.closed(obj, target=target, opt=opt)
            if item is None:
                self._insert(key, obj)
            else:
                self._items.move_to_end(key)
        return Product(obj, tuple(module.exports), item is not None)

    def _insert(self, key, obj):
        size = len(key[0].encode('utf-8')) + len(obj)
        entries, limit = self._limits
        if not entries or size > limit:
            return
        while len(self._items) >= entries or self._bytes + size > limit:
            _, (_, removed) = self._items.popitem(last=False)
            self._bytes -= removed
        self._items[key] = obj, size
        self._bytes += size


def batch(lines, output, target, opt, closed, *, fuse_guards=True, simd=None, loops='expand', no_builtins=False):
    """JSON Lines: one UTF-8 encoded JSON source string in, one result out."""
    session = ObjectSession()
    selected = aidllvm.resolve_simd(target, simd)
    if type(loops) is not str or loops!='expand':
        from loopir import policy
        policy(loops)
    failed = False
    count = 0
    for count, raw in enumerate(lines, 1):
        try:
            source = json.loads(raw.decode('utf-8'))
            if not isinstance(source, str):
                raise ValueError('expected a JSON string containing AID source')
            source.encode('utf-8')  # Reject lone surrogate escapes.
            product = session.compile(source, target, opt, closed=closed, fuse_guards=fuse_guards,
                                      simd=selected,loops=loops,no_builtins=no_builtins)
        except AidError as ex:
            error = json.loads(diagnostic(f'input-{count}', source, ex, 'json'))
            result = dict(ok=False, error=error)
        except (ValueError, RecursionError) as ex:
            result = dict(ok=False, error=dict(message=str(ex)))
        else:
            result = dict(ok=True, symbols=product.symbols, reused=product.reused,
                          sha256=sha256(product.data).hexdigest(),
                          object_base64=base64.b64encode(product.data).decode('ascii'))
        if selected is not None:
            result.update(simd=selected, target=target)
        if no_builtins:
            result['no_builtins']=True
        if loops!='expand':
            result.update(loops=loops if type(loops) is str else loops.arguments())
        failed |= not result['ok']
        print(json.dumps(dict(request=count, **result)), file=output, flush=True)
    if not count:
        raise ValueError('empty batch')
    return int(failed)
