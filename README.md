# Optimal Streaming SRAM Schedules, Presignature-Reuse Fault Laws, and GGM Depth Bounds for Embedded FAEST' (Potluck) and MPC-in-the-Head

Standalone Lean 4 formalization packaged for the Palomar Registry (`formalization.yaml` v0.4).

## Environment Pins
- **Lean toolchain:** `leanprover/lean4:v4.37.1`
- **Mathlib commit:** `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- **Comparator config:** `comparator.json` (`Challenge` vs `FaestPotluckSRAM`)

## Headline Challenge Theorems (Zero Custom Definitions)
- `FaestPotluckSRAM.mpcit_store_all_ge_dp_optimal`
- `FaestPotluckSRAM.mpcit_vole_linear_check_preserved`
- `FaestPotluckSRAM.faest_presignature_reuse_key_recovery`
- `FaestPotluckSRAM.faest_single_fault_differential_leak`
- `FaestPotluckSRAM.faest_potluck_offline_online_conservation`
- `FaestPotluckSRAM.ggm_depth_capacity_bound`

## Reproduction & Verification
```bash
lake exe cache get
bash scripts/verify.sh
```

All library modules compile with `-DautoImplicit=false -DwarningAsError=true`, zero `sorry`, zero custom axioms (strictly `[propext, Classical.choice, Quot.sound]` or empty), and pass fresh independent kernel replay via `lake env leanchecker --verbose --fresh Compare`. The only `sorry` occurrences live exclusively in `Challenge.lean` per the Palomar Comparator interface.

## License
Apache-2.0
