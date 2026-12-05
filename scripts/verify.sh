#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

MODE="${1:---source-only}"

usage() {
  cat <<'EOF'
Usage: ./scripts/verify.sh [--source-only | --t12 | --audit-only | --b1]

Modes:
  --source-only   Verify frozen T12 SHA-256 (110 files) and scan all 211 Lean
                  files for sorry/admit/custom axioms/native_decide (no Lean needed).
  --t12           Run --source-only plus `lake build` on the standalone frozen T12
                  library (no goldbach-frontier or grh-compact required).
  --audit-only    Run --source-only plus Lean kernel audits on B1 (requires prebuilt
                  artifacts or a prior B1 build + scripts/setup_b1_upstream.py).
  --b1            Run --source-only, build B1 endpoint + complete B1 + frozen T12,
                  and run all Lean kernel audits (requires scripts/setup_b1_upstream.py).
EOF
}

check_frozen_sha256() {
  echo "[1/2] Checking frozen T12 SHA-256 manifest (110 files)..."
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c scripts/frozen-t12.sha256 >/dev/null
  else
    shasum -a 256 -c scripts/frozen-t12.sha256 >/dev/null
  fi
  echo "OK: All 110 frozen T12 source files match scripts/frozen-t12.sha256."
}

check_source_shortcuts() {
  echo "[2/2] Scanning Lean source files for forbidden shortcuts..."
  python3 - <<'PY'
from pathlib import Path
import re

files = sorted(Path("b1/GoldbachB1").rglob("*.lean")) + sorted(Path("GoldbachT12").rglob("*.lean"))
files += [Path("b1/GoldbachB1.lean"), Path("GoldbachT12.lean")]
pattern = re.compile(
    r"^\s*(?:private\s+)?axiom\b|\b(?:sorry|admit|native_decide|implemented_by)\b",
    re.M,
)
bad = [str(f) for f in files if pattern.search(f.read_text(encoding="utf-8"))]
if bad:
    raise SystemExit("Forbidden proof shortcuts found in: " + ", ".join(bad))
print(f"OK: Source audit passed across {len(files)} Lean files (0 sorry, 0 admit, 0 custom axioms).")
PY
}

ensure_b1_manifest() {
  if [[ ! -f b1/lake-manifest.json ]]; then
    echo "ERROR: b1/lake-manifest.json not found." >&2
    echo "Run: python3 scripts/setup_b1_upstream.py --fetch-mathlib-cache" >&2
    exit 1
  fi
}

case "$MODE" in
  -h|--help)
    usage
    exit 0
    ;;
  --source-only)
    check_frozen_sha256
    check_source_shortcuts
    ;;
  --t12)
    check_frozen_sha256
    check_source_shortcuts
    echo "Building standalone frozen T12 root..."
    lake --no-ansi build
    echo "OK: Frozen T12 default build passed."
    ;;
  --audit-only)
    check_frozen_sha256
    check_source_shortcuts
    ensure_b1_manifest
    echo "Running endpoint statement, proof path, and axiom audit..."
    lake --no-ansi -d b1 env lean "$ROOT_DIR/scripts/AuditEndpointB1.lean"
    echo "Running full B1 transitive axiom audit..."
    lake --no-ansi -d b1 env lean "$ROOT_DIR/scripts/AuditB1.lean"
    echo "Running B1 transitive module/axiom graph audit..."
    lake --no-ansi -d b1 env lean "$ROOT_DIR/scripts/AuditB1Graph.lean"
    echo "OK: All B1 kernel audits passed."
    ;;
  --b1)
    check_frozen_sha256
    check_source_shortcuts
    ensure_b1_manifest
    echo "Building closed B1 endpoint..."
    lake --no-ansi -d b1 build +GoldbachB1.B1_Endpoint29_225
    echo "Auditing closed B1 endpoint..."
    lake --no-ansi -d b1 env lean "$ROOT_DIR/scripts/AuditEndpointB1.lean"
    echo "Building complete B1 and frozen T12 roots..."
    lake --no-ansi -d b1 build
    lake --no-ansi build
    echo "Running full B1 transitive audits..."
    lake --no-ansi -d b1 env lean "$ROOT_DIR/scripts/AuditB1.lean"
    lake --no-ansi -d b1 env lean "$ROOT_DIR/scripts/AuditB1Graph.lean"
    echo "OK: Full B1 build and kernel audits passed."
    ;;
  *)
    usage >&2
    exit 2
    ;;
esac
