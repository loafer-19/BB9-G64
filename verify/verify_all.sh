#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
echo "=== BB(9) > G_64 (P6_G64) Independent Verification Suite ==="

if command -v node >/dev/null 2>&1; then
  echo ""
  echo "[1/3] Running Node.js universal finite-window & BigInt 3-adic verifiers..."
  node "$ROOT_DIR/verify/symbolic_proof_p6.mjs"
  node "$ROOT_DIR/verify/prove_p6_arithmetic.mjs"
else
  echo "[1/3] node not found; skipping Node.js checks."
fi

if command -v rustc >/dev/null 2>&1; then
  echo ""
  echo "[2/3] Compiling & running standalone Rust red-team verifiers..."
  TMPDIR_V="$(mktemp -d)"
  trap 'rm -rf "$TMPDIR_V"' EXIT
  rustc -O "$ROOT_DIR/verify/redteam_p6_g64.rs" -o "$TMPDIR_V/redteam_p6_g64"
  "$TMPDIR_V/redteam_p6_g64"
  rustc -O "$ROOT_DIR/verify/redteam_complete_symbolic_proof.rs" -o "$TMPDIR_V/redteam_sym"
  "$TMPDIR_V/redteam_sym"
  rustc -O "$ROOT_DIR/verify/redteam_p6_full_audit.rs" -o "$TMPDIR_V/redteam_audit"
  "$TMPDIR_V/redteam_audit"
else
  echo "[2/3] rustc not found; skipping Rust checks."
fi

if command -v lake >/dev/null 2>&1; then
  echo ""
  echo "[3/3] Clean-building zero-Mathlib Lean 4 formal proof & printing axioms..."
  (cd "$ROOT_DIR/lean4" && lake clean && lake build)
else
  echo "[3/3] lake not found; skipping Lean 4 build."
fi

echo ""
echo "=== ALL AVAILABLE VERIFICATION CHECKS PASSED ==="
