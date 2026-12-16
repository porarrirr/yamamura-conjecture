#!/usr/bin/env bash
# Accepts the GRH package and Yamamura package after their endpoint builds.
set -euo pipefail
if [[ $# != 2 && ( $# != 3 || ${3:-} != --replay-proof ) ]]; then
  echo "Usage: bash scripts/audit_pinned_weil.sh PROVIDER_PACKAGE CONSUMER_PACKAGE [--replay-proof]" >&2
  exit 2
fi
template_dir=$(cd "$(dirname "$0")" && pwd -P)
provider=$(cd "$1" && pwd -P)
consumer=$(cd "$2" && pwd -P)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

python3 - "$template_dir/.." "$provider" "$consumer" <<'PY'
import json
import sys
from pathlib import Path

integration, provider, consumer = map(Path, sys.argv[1:])

def dependencies(project):
    manifest = json.loads((project / "lake-manifest.json").read_text())
    return {package["name"]: (package["url"], package["rev"], package["subDir"])
            for package in manifest["packages"]}

expected = dependencies(integration)
if expected["mathlib"][1] != "fc4f59e577feb1a4956671bc04ac18aaaf8cd842":
    sys.exit("Unexpected Mathlib revision")
for project in (integration, provider, consumer):
    if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0":
        sys.exit(f"Unexpected Lean version in {project}")
    if dependencies(project) != expected:
        sys.exit(f"Dependency pins differ in {project}")
if (integration / "Yamamura/Target.lean").read_bytes() != (consumer / "Yamamura/Target.lean").read_bytes():
    sys.exit("The consumer changed the fixed target")
PY

cp "$template_dir/ExternalWeilAudit.lean.in" "$scratch/ExternalWeilAudit.lean"
lake --dir "$consumer" env bash -eu -o pipefail -c '
  export LEAN_PATH="$1:$2/.lake/build/lib/lean:$LEAN_PATH"
  cd "$1"
  lean --version
  leanchecker --verbose Main
  leanchecker --verbose Yamamura.Research.WeilSourceBridge
  lean -DwarningAsError=true -o ExternalWeilAudit.olean ExternalWeilAudit.lean
  leanchecker --verbose ExternalWeilAudit
  if [[ "$3" == "--replay-proof" ]]; then
    leanexport ExternalWeilAudit -- Yamamura.Research.PinnedWeil.symmetric_outside_residual \
      Yamamura.Research.PinnedWeil.conjecture_iff_residual > joint.export
    leanchecker --from-export joint.export
  fi
' audit "$scratch" "$provider" "${3:-}"
