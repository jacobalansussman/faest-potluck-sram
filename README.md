# Dynamic-Programming Streaming Schedules, Binary GGM Copath Minimality, and VOLE Polynomial-Hash Soundness for Embedded FAEST' (Potluck) and MPC-in-the-Head

Standalone Lean 4 formalization packaged for the Palomar Registry (`formalization.yaml` v0.4).

## Environment Pins
- **Lean toolchain:** `leanprover/lean4:v4.37.1`
- **Mathlib commit:** `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- **Comparator config:** `comparator.json` (`Challenge` vs `FaestPotluckSRAM`)

## Headline Challenge Theorems
1. **`FaestPotluckSRAM.streaming_checkpoint_dp_optimal`** (`FaestPotluckSRAM/CheckpointDP.lean`): Exact global Bellman 0/1 dynamic-programming optimality over all `2^m` checkpoint subsets `S : Finset (Fin m)` under an SRAM capacity budget `B` (both achievability and universal lower bound).
2. **`FaestPotluckSRAM.interval_demand_dp_primal_dual_optimal`** (`FaestPotluckSRAM/IntervalDemandDP.lean`): Exact primal–dual minimax optimality of the `O(m^2)` interval-demand DP `intervalDP w`, proving primal interval feasibility, telescoping total cost, existence of a strictly increasing disjoint-interval dual chain partitioning `[0, m)`, and universal optimality over all non-negative interval-feasible allocations.
3. **`FaestPotluckSRAM.ggm_copath_unique_and_minimal`** (`FaestPotluckSRAM/GGMCopath.lean`): Formal depth-`d` binary GGM seed tree over leaves `Fin d → Bool`, proving exact unique copath coverage of all non-target leaves and the exact information-theoretic punctured-opening lower bound `d ≤ C.card` for every valid subtree-prefix cover `C`.
4. **`FaestPotluckSRAM.vole_poly_hash_soundness_and_reuse`** (`FaestPotluckSRAM/VolePolyHash.lean`): Over any field `K` and transcript length `N`, proves completeness and polynomial-hash aggregation soundness (at most `N - 1` false-accept challenges in any finite set `S : Finset K` whenever any coordinate is corrupted, via `Polynomial.card_roots'`), together with presignature-reuse linear key extraction `(z₁ - z₂) / (c₁ - c₂) = k`.

## Reproduction & Verification
```bash
lake exe cache get
bash scripts/verify.sh
```

All library modules compile with `-DautoImplicit=false -DwarningAsError=true`, zero `sorry`, and zero custom axioms (`Compare.lean` runs `#print axioms` showing only subsets of `[propext, Classical.choice, Quot.sound]` and serves as the target for fresh independent kernel replay via `lake env leanchecker --verbose --fresh Compare`). `scripts/verify.sh` additionally runs a structural kernel `Expr` equality check verifying that every headline theorem type and every helper definition (`dpMinRecomp`, `intervalDP`, `ggmMatches`, `ggmCopath`) matches identically between `Challenge` and `FaestPotluckSRAM`. The only `sorry` occurrences live exclusively in `Challenge.lean` per the Palomar Comparator interface.

## License
Apache-2.0
