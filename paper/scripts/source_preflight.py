#!/usr/bin/env python3
"""Check manuscript encoding and Pandoc math nodes, without opening any PDF."""

from __future__ import annotations

import argparse
import json
import re
import subprocess
from collections.abc import Iterator
from pathlib import Path
from typing import Any

READER = "markdown+raw_tex+tex_math_single_backslash"
TEX_ENV = re.compile(r"\s*\\begin\{([A-Za-z*]+)\}[\s\S]*\\end\{\1\}\s*")
MATH_ONLY = re.compile(
    r"\\(?:alpha|beta|gamma|delta|epsilon|kappa|lambda|rho|sigma|theta|"
    r"omega|nu|pi|sqrt|frac|times|cdots|sum|prod|infty|mathbb|mathrm|"
    r"operatorname|dot|partial|preceq|succeq|leq|geq)\b"
)


def nodes(value: Any) -> Iterator[dict[str, Any]]:
    if isinstance(value, dict):
        yield value
        for item in value.values():
            yield from nodes(item)
    elif isinstance(value, list):
        for item in value:
            yield from nodes(item)


def inspect_source(source: Path) -> dict[str, Any]:
    text = source.read_bytes().decode("utf-8")
    errors: list[str] = []
    for number, line in enumerate(text.split("\n"), 1):
        for index, char in enumerate(line):
            if ord(char) < 32 and char not in "\t\r":
                errors.append(f"line {number}: unexpected control U+{ord(char):04X}")
            if char == "\r" and index != len(line) - 1:
                errors.append(f"line {number}: lone carriage return inside text")
        if "\t" in line.lstrip(" \t"):
            errors.append(f"line {number}: embedded tab; possible escaped TeX such as \\times")
    if errors:
        raise ValueError("\n".join(errors))
    result = subprocess.run(
        ["pandoc", str(source), "--from", READER, "--to", "json"],
        check=True,
        capture_output=True,
        text=True,
    )
    counts = {"inline_math": 0, "display_math": 0, "raw_tex_blocks": 0}
    for node in nodes(json.loads(result.stdout)):
        kind, content = node.get("t"), node.get("c")
        if kind == "Math":
            key = "inline_math" if content[0]["t"] == "InlineMath" else "display_math"
            counts[key] += 1
        elif kind == "RawBlock" and content[0] in {"tex", "latex"}:
            counts["raw_tex_blocks"] += 1
        elif kind == "RawInline" and content[0] in {"tex", "latex"}:
            if TEX_ENV.fullmatch(content[1]):
                # Pandoc can classify a complete raw equation as RawInline.
                counts["raw_tex_blocks"] += 1
                continue
            if MATH_ONLY.search(content[1]):
                errors.append(
                    "Math-only TeX parsed outside math: "
                    + repr(content[1])
                    + "; use $...$ or intact \\(...\\) delimiters"
                )
    if errors:
        raise ValueError("\n".join(errors))
    return {"source": str(source), "reader": READER, **counts}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    try:
        report = inspect_source(args.source)
    except (ValueError, UnicodeDecodeError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"manuscript source error: {error}\n")
    data = json.dumps(report, indent=2) + "\n"
    if args.report:
        args.report.write_text(data)
    print(data, end="")


if __name__ == "__main__":
    main()
