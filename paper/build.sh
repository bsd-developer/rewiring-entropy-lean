#!/usr/bin/env bash
# Publish the canonical PDF only after two successful compiler passes.
set -euo pipefail
PAPER_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$PAPER_DIR"
SRC=manuscript/main.md
[[ -f "$SRC" ]] || { printf 'no such manuscript: %s\n' "$SRC" >&2; exit 1; }
OUT_BASENAME="$(basename "${SRC%.md}")"
mkdir -p build/local/attempts
ATTEMPT="$(mktemp -d "build/local/attempts/${OUT_BASENAME}.XXXXXX")"
on_exit() {
  status=$?
  if (( status != 0 )); then
    printf 'Build failed; previous published PDF was not changed.\nAttempt: %s/%s\n' \
      "$PAPER_DIR" "$ATTEMPT" >&2
  fi
}
trap on_exit EXIT
"${PYTHON:-python3}" scripts/source_preflight.py "$SRC" \
  --report "$ATTEMPT/source-format.json"
pandoc "$SRC" \
  --standalone \
  --from markdown+raw_tex+tex_math_single_backslash \
  --to latex \
  --output "$ATTEMPT/${OUT_BASENAME}.tex" \
  --include-in-header=preamble.tex \
  --citeproc --fail-if-warnings \
  --bibliography=bib/references.bib \
  --number-sections \
  -V documentclass:article \
  -V papersize:a4 \
  -V geometry:top=25mm,bottom=25mm,left=27mm,right=27mm \
  -V fontsize=11pt \
  -V colorlinks=true \
  -V linkcolor=inkblue \
  -V citecolor=inkblue \
  -V urlcolor=inkblue \
  >"$ATTEMPT/pandoc.stdout" 2>"$ATTEMPT/pandoc.stderr" || {
    cat "$ATTEMPT/pandoc.stderr" >&2
    exit 1
  }
for pass in 1 2; do
  xelatex -interaction=nonstopmode -halt-on-error -file-line-error \
    -output-directory="$ATTEMPT" "$ATTEMPT/${OUT_BASENAME}.tex" \
    >"$ATTEMPT/${OUT_BASENAME}.pass${pass}.log" 2>&1 || {
      tail -70 "$ATTEMPT/${OUT_BASENAME}.pass${pass}.log" >&2
      exit 1
    }
done
[[ -s "$ATTEMPT/${OUT_BASENAME}.pdf" ]] || {
  printf 'Compiler returned no completed output.\n' >&2
  exit 1
}
for ext in tex log aux pass1.log pass2.log; do
  if [[ -f "$ATTEMPT/${OUT_BASENAME}.$ext" ]]; then
    cp "$ATTEMPT/${OUT_BASENAME}.$ext" "build/local/${OUT_BASENAME}.$ext"
  fi
done
cp "$ATTEMPT/source-format.json" "build/local/${OUT_BASENAME}.source-format.json"
mv -f "$ATTEMPT/${OUT_BASENAME}.pdf" "build/local/${OUT_BASENAME}.pdf"
cp "build/local/${OUT_BASENAME}.pdf" entropy-production-rewiring.pdf
printf 'wrote paper/entropy-production-rewiring.pdf\n'
