#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
pdflatex -interaction=nonstopmode -halt-on-error IndepDomination.tex
pdflatex -interaction=nonstopmode -halt-on-error IndepDomination.tex
rm -f IndepDomination.aux IndepDomination.log IndepDomination.out
echo "Built $(pwd)/IndepDomination.pdf"
