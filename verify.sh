#!/usr/bin/env bash
# Rebuild from source in an empty directory, audit and replay proofs.
# MATHLIB_PACKAGES can be set to a matching populated .lake/packages.
set -euo pipefail
cd "$(dirname "$0")"
if [ -z "${MATHLIB_PACKAGES:-}" ]; then
  if [ ! -d .lake/packages/mathlib/.lake/build/lib/lean ]; then
    lake exe cache get
  fi
  MATHLIB_PACKAGES="$PWD/.lake/packages"
fi
packages="$(cd "$MATHLIB_PACKAGES" && pwd)"
python3 - "$packages" <<'PY'
import json, pathlib, subprocess, sys
packages = pathlib.Path(sys.argv[1])
for dep in json.loads(pathlib.Path("lake-manifest.json").read_text())["packages"]:
    path = packages / dep["name"]
    rev = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    if rev != dep["rev"]:
        sys.exit("Dependency revision mismatch in " + dep["name"])
    print(dep["name"], rev)
PY
export PATH="$(lean --print-prefix)/bin:$PATH"
# Limit simultaneous replay tasks on machines with modest amounts of RAM.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/CriticalSets"
cp CriticalSets/*.lean "$tmp/CriticalSets/"
cp CriticalSets.lean Audit.lean lean-toolchain "$tmp/"
cd "$tmp"
export LEAN_PATH="$PWD"
for dep in mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible Cli; do
  export LEAN_PATH="$LEAN_PATH:$packages/$dep/.lake/build/lib/lean"
done
files=(Rainbow Sampling Parameters Pruning Binary Dominant Density Cochain Signs Frame Boundary Mesh Tests Link Tables Choice ArrayData Branch Design TreeColor Profiles Network Placement Recolor Triangle Realize Boxes Geometry Packing Coordinates Growth Assembly Interpolation Orders RegularBipartite RegularPools RegularBlock RegularAssembly RegularTriangle RegularExact RegularRobust RegularNecessary RegularLayer RegularOrders Relay Decode Signals Bridge AllColors Circuit CoordinatesR Masks Wires Shade Pins Synchronized Plate Embedding Selection Survivors Legal Old Obstruction PaintPools Direct Totals Parity Bounds Slices Ceiling Five Occupy Folding OrdersR Build Scales Threshold Prescribed Statement)
if [ "${#files[@]}" -ne "$(find CriticalSets -name '*.lean' | wc -l)" ]; then
  echo "Verification list does not match source tree." >&2
  exit 1
fi
for file in "${files[@]}"; do
  echo "Checking CriticalSets/$file.lean"
  lean -DwarningAsError=true -o "CriticalSets/$file.olean" "CriticalSets/$file.lean"
done
echo "Checking CriticalSets.lean"
lean -DwarningAsError=true -o CriticalSets.olean CriticalSets.lean
lean -DwarningAsError=true Audit.lean > audit.log
cat audit.log
python3 - <<'PY'
from pathlib import Path
import re
script = Path("Audit.lean").read_text()
targets = re.findall(r"^#print axioms (\S+)",script,re.M)
audit = Path("audit.log").read_text()
if not {"CriticalSets.order_of_growth", "CriticalSets.main", "CriticalSets.degree_bound", "CriticalSets.triangle_main", "CriticalSets.Regular.complete_certificate","CriticalSets.Regular.necessary","CriticalSets.Regular.regularize", "CriticalSets.Regular.sufficient", "CriticalSets.Regular.prescribed_degree", "CriticalSets.Regular.theorem_1_2"} <= set(targets):
    raise RuntimeError("Main theorems missing from audit")
for theorem in targets:
    expected = "'" + theorem + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if theorem in {"CriticalSets.Regular.Layer.route", "CriticalSets.Regular.intervals"}:
        # These constructive proofs do not use Classical.choice.
        expected = "'" + theorem + "' depends on axioms: [propext, Quot.sound]"
    if audit.splitlines().count(expected) != 1:
        raise RuntimeError("Unexpected axiom report for " + theorem)
print("Audited",len(targets),"statements.")
PY
leanchecker -v CriticalSets
echo "Lean kernel replay completed."
if [ "${REPLAY_PARANOID:-0}" = 1 ]; then
  leanchecker-paranoid -v CriticalSets
  echo "Paranoid kernel replay completed."
fi
if [ "${REPLAY_FRESH:-0}" = 1 ]; then
  leanchecker --fresh -v CriticalSets
  echo "Fresh replay of CriticalSets and its complete dependency closure finished."
fi
