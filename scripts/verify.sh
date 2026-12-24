#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

echo "=== 1. Lake build ==="
lake build FaestPotluckSRAM Compare

echo "=== 2. Zero-cheat scan (excluding Challenge.lean) ==="
if grep -rnE '\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx|ofReduceBool|partial)\b' \
    FaestPotluckSRAM.lean FaestPotluckSRAM/ Compare.lean; then
  echo "ERROR: Forbidden cheat token found!"
  exit 1
fi
echo "ZERO cheat tokens found."

echo "=== 3. Strict -DautoImplicit=false -DwarningAsError=true ==="
for f in FaestPotluckSRAM/CheckpointDP.lean \
         FaestPotluckSRAM/IntervalDemandDP.lean \
         FaestPotluckSRAM/GGMCopath.lean \
         FaestPotluckSRAM/VolePolyHash.lean \
         FaestPotluckSRAM.lean \
         Compare.lean; do
  echo "  Checking $f ..."
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done

echo "=== 4. Challenge.lean compiles cleanly ==="
lake build Challenge

echo "=== 5. Exact kernel Expr comparison (Challenge vs FaestPotluckSRAM) ==="
TMP_CMP="/tmp/check_expr_eq_d.lean"
trap 'rm -f "$TMP_CMP"' EXIT
cat << 'EOF' > "$TMP_CMP"
import Lean

open Lean

def checkName (envC envS : Environment) (n : Name) (checkVal : Bool) : IO Bool := do
  match envC.find? n, envS.find? n with
  | some ciC, some ciS =>
    let lpEq := ciC.levelParams == ciS.levelParams
    let tyEq := ciC.type == ciS.type
    let valEq := if checkVal then ciC.value? == ciS.value? else true
    if lpEq && tyEq && valEq then
      IO.println s!"PASS: {n} (levelParams={lpEq}, type={tyEq}, value={valEq})"
      return true
    else
      IO.println s!"FAIL: {n} (levelParams={lpEq}, type={tyEq}, value={valEq})"
      return false
  | none, _ =>
    IO.println s!"FAIL: {n} missing in Challenge"
    return false
  | _, none =>
    IO.println s!"FAIL: {n} missing in FaestPotluckSRAM"
    return false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let envC ← importModules #[{ module := `Challenge }] {} 0
  let envS ← importModules #[{ module := `FaestPotluckSRAM }] {} 0
  let thms : List Name := [
    `FaestPotluckSRAM.streaming_checkpoint_dp_optimal,
    `FaestPotluckSRAM.interval_demand_dp_primal_dual_optimal,
    `FaestPotluckSRAM.ggm_copath_unique_and_minimal,
    `FaestPotluckSRAM.vole_poly_hash_soundness_and_reuse
  ]
  let defs : List Name := [
    `FaestPotluckSRAM.dpMinRecomp,
    `FaestPotluckSRAM.intervalDP,
    `FaestPotluckSRAM.ggmMatches,
    `FaestPotluckSRAM.ggmCopath
  ]
  let mut ok := true
  for t in thms do
    let r ← checkName envC envS t false
    ok := ok && r
  for d in defs do
    let r ← checkName envC envS d true
    ok := ok && r
  if ok then
    IO.println "ALL COMPARATOR EXACT-EXPR CHECKS PASSED!"
  else
    throw <| IO.userError "COMPARATOR EXACT-EXPR CHECK FAILED!"
EOF
lake env lean --run "$TMP_CMP"
rm -f "$TMP_CMP"

echo "=== 6. Fresh independent kernel replay (leanchecker) ==="
lake env leanchecker --verbose --fresh Compare

echo "=== ALL VERIFICATION CHECKS PASSED ==="
