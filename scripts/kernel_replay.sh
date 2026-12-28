#!/usr/bin/env bash
# Runs the kernel of Lean a second time over all declarations of the given libraries,
# with the program `leanchecker` that is a part of Lean. Build the libraries first.
#
#     bash scripts/kernel_replay.sh RWRETrees StatementCheck
#
# The program checks every module whose name begins with one of the arguments. The script
# confirms that no source file of the libraries was left out. The program needs several
# gigabytes of memory for each of its threads if there is more than one.
set -euo pipefail
cd "$(dirname "$0")/.."

log="$(mktemp)"
trap 'rm -f "$log"' EXIT
LEAN_NUM_THREADS=1 lake env "$(lean --print-prefix)/bin/leanchecker" --verbose "$@" > "$log"

modules=0
for library in "$@"; do
  while IFS= read -r file; do
    module="${file%.lean}"
    module="${module//\//.}"
    if ! grep -qxF "replaying $module" "$log"; then
      echo "kernel replay: the module $module was not checked" >&2
      exit 1
    fi
    modules=$((modules + 1))
  done < <(find "$library.lean" "$library" -name '*.lean')
done
if [[ "$modules" -eq 0 ]]; then
  echo "kernel replay: there are no modules" >&2
  exit 1
fi
echo "KERNEL REPLAY OK ($modules modules)"
