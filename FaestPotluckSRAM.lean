module

public import FaestPotluckSRAM.CheckpointDP
public import FaestPotluckSRAM.IntervalDemandDP
public import FaestPotluckSRAM.GGMCopath
public import FaestPotluckSRAM.VolePolyHash

@[expose] public section

/-!
# FaestPotluckSRAM — Root Module

Re-exports the four headline verified theorems:
1. `FaestPotluckSRAM.streaming_checkpoint_dp_optimal`
2. `FaestPotluckSRAM.interval_demand_dp_primal_dual_optimal`
3. `FaestPotluckSRAM.ggm_copath_unique_and_minimal`
4. `FaestPotluckSRAM.vole_poly_hash_soundness_and_reuse`
-/

end
