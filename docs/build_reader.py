#!/usr/bin/env python3
"""Build a self-contained offline reader from the project's trusted Markdown."""
from __future__ import annotations

import argparse
from base64 import b64encode
from html import escape, unescape
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
sys.path.insert(0, str(PROJECT))
from check import compile_source
from aidllvm import emit


def compile_ipc() -> str:
    """Check that the demo compiles to the same IR as the tested decoder."""
    src = (PROJECT / "examples/ipc.aid").read_text(encoding="utf-8")
    ir = compile_source(src, "wasm32").ir
    if ir != (PROJECT / "verification/ipc.ll").read_text(encoding="utf-8"):
        raise ValueError("IR differs from verification/ipc.ll. Re-run the verification suite.")
    # Same export attribute as in verification/wasm.py for this one leaf function.
    pattern = r"(?m)^(define\s+i64\s+@ipc_extra\(i64\s+%[.\w]+\))\s*\{"
    ir, count = re.subn(pattern, r'\1 "wasm-export-name"="ipc_extra" {', ir)
    if count != 1:
        raise ValueError("Expected one definition of i64 @ipc_extra(i64)")
    return b64encode(emit(ir, "wasm32", "obj", 2)).decode("ascii")


def plain(fragment: str) -> str:
    return unescape(re.sub(r"<[^>]*>", "", fragment)).strip()


def highlight_aid(block: re.Match) -> str:
    # Plain text output from Pandoc. Preserve the exact selectable source.
    text = unescape(block[2])
    pattern = (
        r'(?P<co>//[^\n]*)|(?P<st>"(?:[^"\\]|\\.)*")'
        r'|(?P<kw>\b(?:proc|let|guard|if|else|return|uses|stage|publish|on|cancel|accept|consume|give|take|'
        r'borrow|region|unsafe|record|union|enum|match|case|type|const|module|effect|'
        r'protocol|state|transition|for|in|while|loop|break|continue|var|view|move)\b)'
        r'|(?P<dt>\b(?:[ui](?:8|16|32|64|128|size)|bool|unit|never|addr|slot|signal)\b)'
        r'|(?P<dv>\b(?:0x[\da-fA-F_]+|[0-9][0-9_]*)\b)'
        r'|(?P<fu>\b[A-Za-z_]\w*(?=\())'
    )
    out = [block[1]]
    end = 0
    for m in re.finditer(pattern, text):
        out.extend((escape(text[end:m.start()]), f'<span class="{m.lastgroup}">',
                    escape(m[0]), "</span>"))
        end = m.end()
    out.extend((escape(text[end:]), block[3]))
    return "".join(out)


def convert(source: Path, destination: Path):
    if source.resolve() == destination.resolve():
        raise ValueError("Source and destination must be different files")
    article = subprocess.run(
        ["pandoc", "-f", "gfm", "-t", "html5", "--wrap=none"],
        input=source.read_bytes(), stdout=subprocess.PIPE, check=True
    ).stdout.decode("utf-8")
    if article.count("<!--IPC_DEMO-->") != 1:
        raise ValueError("Put <!--IPC_DEMO--> on its own line, exactly once")
    h1 = re.search(r"<h1\b[^>]*>(.*?)</h1>", article, re.S)
    if not h1:
        raise ValueError("Missing H1 title")
    items = []
    for i, (identifier, fragment) in enumerate(
            re.findall(r'<h2\b[^>]*?\bid="([^"]*)"[^>]*>(.*?)</h2>', article, re.S), 1):
        text = plain(fragment)
        number = re.match(r"^(\d+)[.)]\s+(.+)$", text)
        index, label = (int(number[1]), number[2]) if number else (i, text)
        items.append(f'<a href="#{identifier}"><span>{index:02d}</span>'
                     f'<span>{escape(label)}</span></a>')
    if not items:
        raise ValueError("Missing H2 chapters")
    article = re.sub(r'(<pre class="(?:aid|aidlang)"><code>)(.*?)(</code></pre>)',
                     highlight_aid, article, flags=re.S)
    article = article.replace("<table", '<div class="table-wrap" tabindex="0"><table')
    article = article.replace("</table>", "</table></div>")
    article = article.replace('<a href="https://',
                              '<a target="_blank" rel="noopener noreferrer" href="https://')
    template = (HERE / "reader.html.in").read_text(encoding="utf-8")
    demo = re.search(r"<!--DEMO_START-->(.*?)<!--DEMO_END-->", template, re.S)
    if not demo:
        raise ValueError("Missing demo template")
    template = template.replace(demo[0], "")
    values = {"TITLE": escape(plain(h1[1])), "TOC": "\n".join(items), "WASM": compile_ipc(),
              "ARTICLE": article.replace("<!--IPC_DEMO-->", demo[1])}
    result = re.sub(r"@@(TITLE|TOC|ARTICLE|WASM)@@", lambda m: values[m[1]], template)
    destination.write_text(result, encoding="utf-8")
    print(f"{destination}: {len(items)} chapters, {len(result.encode('utf-8'))} bytes. "
          "Compiled IPC IR matches verification/ipc.ll.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, nargs="?", default=PROJECT / "AID-Language-0.1.md")
    parser.add_argument("output", type=Path, nargs="?")
    args = parser.parse_args()
    try:
        convert(args.input, args.output or args.input.with_suffix(".html"))
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as err:
        sys.exit(f"Could not build HTML: {err}")
