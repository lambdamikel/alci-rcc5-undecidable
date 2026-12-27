#!/bin/sh
# Builds everything, checks that the definitions in Challenge.lean and in the proof library are the
# same text, and runs Comparator with Lean's kernel and two independent ones (nanoda, con-ron).
# Needs elan and bwrap. Takes less than a minute.
set -e
cd "$(dirname "$0")/.."
T=$(mktemp -d); trap 'rm -r "$T"' EXIT
sed -n '/^\/-! ## 1\. /,/^end CM2/p' Challenge.lean > "$T/a"
sed -n '/^\/-! ## 1\. /,/^end CM2/p' ALCIRCC5/Definitions.lean > "$T/b"
test -s "$T/a"; cmp "$T/a" "$T/b"; echo "definitions: same text"
lake build
P=$(lean --print-prefix)
python3 - "$P" > "$T/c.json" <<'PY'
import json, sys
c = json.load(open("comparator.json")); p = sys.argv[1]
c["external_kernels"] = {"nanoda": [p + "/bin/nanoda_bin"], "con-ron": [p + "/bin/con-ron"]}
print(json.dumps(c))
PY
lake comparator --config "$T/c.json"
