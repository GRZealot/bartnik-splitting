#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/paper
n=Bartnik_proof_note
cp "paper/$n.tex" "paper/$n.bib" build/paper/
cd build/paper
compile() {
  pdflatex -halt-on-error -interaction=nonstopmode "$n.tex" > "$1.stdout" || { tail -30 "$1.stdout"; exit 1; }
}
compile first
bibtex "$n"
compile second
compile third
cp "$n.aux" previous.aux
cp "$n.toc" previous.toc
compile fourth
cmp "$n.aux" previous.aux
cmp "$n.toc" previous.toc
cmp "$n.bbl" "../../paper/$n.bbl"
if grep -E 'undefined references|undefined citations|Overfull|^!' "$n.log"; then exit 1; fi
if command -v pdftotext >/dev/null; then
  pdftotext -layout "$n.pdf" current.txt
  pdftotext -layout "../../paper/$n.pdf" reference.txt
  cmp current.txt reference.txt
fi
echo "Paper built in build/paper/"
