#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$LEAN_DIR"

COMPARATOR_FLAGS=()
if ! command -v bwrap >/dev/null 2>&1; then
  echo "[verify] Note: 'bwrap' not found (expected on macOS); running lake comparator with --inadvisably-no-sandbox."
  COMPARATOR_FLAGS+=(--inadvisably-no-sandbox)
fi

verify_one() {
  local cfg="$1"
  if [[ ! -f "$cfg" ]]; then
    echo "[verify] ERROR: config not found: $cfg" >&2
    exit 2
  fi
  echo "============================================================"
  echo "[verify] Running lake comparator on $cfg"
  echo "============================================================"
  lake comparator "${COMPARATOR_FLAGS[@]}" --config "$cfg"
  echo "[verify] PASS: $cfg"
}

if [[ $# -eq 0 ]] || [[ "$1" == "--all" ]]; then
  shopt -s nullglob
  cfgs=(comparator/*.json)
  if [[ ${#cfgs[@]} -eq 0 ]]; then
    echo "[verify] No comparator configs found in comparator/*.json"
    exit 0
  fi
  for cfg in "${cfgs[@]}"; do
    verify_one "$cfg"
  done
else
  for arg in "$@"; do
    if [[ -f "$arg" ]]; then
      verify_one "$arg"
    else
      verify_one "comparator/${arg}.json"
    fi
  done
fi

echo "[verify] All requested comparator checks passed!"
