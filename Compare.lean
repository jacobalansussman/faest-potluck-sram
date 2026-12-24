module

public import FaestPotluckSRAM

@[expose] public section

/-! Axiom audit and fresh `leanchecker` replay target for `FaestPotluckSRAM`. -/

#print axioms FaestPotluckSRAM.streaming_checkpoint_dp_optimal
#print axioms FaestPotluckSRAM.interval_demand_dp_primal_dual_optimal
#print axioms FaestPotluckSRAM.ggm_copath_unique_and_minimal
#print axioms FaestPotluckSRAM.vole_poly_hash_soundness_and_reuse

end
