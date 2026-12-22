#!/usr/bin/env bash
# Clean build with warnings as errors, comparison of statements and axioms with audit.txt, and a second
# pass through the kernel, one module at a time to spare memory.
#   LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PACKAGE_DIR:?set LEAN_PACKAGE_DIR to the .lake/packages folder with Mathlib}"
sources=$(find LexicographicCliques ErdosHajnal -name '*.lean' | sort)
if grep -nwE 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|set_option' $sources; then
  echo "found a disallowed shortcut" >&2; exit 1
fi
rm -rf .lake/direct
mkdir -p .lake
make -j"${JOBS:-2}" WERROR=1 | tee .lake/build.log
grep -vE '^built ' .lake/build.log | diff -u audit.txt -
libs=$(printf '%s:' "$LEAN_PACKAGE_DIR"/*/.lake/build/lib/lean)
lean=$(command -v lean || echo "$HOME/.elan/bin/lean")
for file in $sources; do
  module=$(echo "${file%.lean}" | tr / .)
  LEAN_PATH=".lake/direct:$libs" "${lean%lean}leanchecker" "+$(cat lean-toolchain)" "$module"
  echo "kernel accepts $module"
done
echo PASS
