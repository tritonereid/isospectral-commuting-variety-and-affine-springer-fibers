#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake env lean --version
shopt -s globstar
for source in Commuting/**/*.lean; do
  module="${source%.lean}"
  module="${module//\//.}"
  grep -Fxq "import $module" Commuting.lean || { echo "Missing import of $module"; exit 1; }
done
lake build
lake env lean Audit.lean
