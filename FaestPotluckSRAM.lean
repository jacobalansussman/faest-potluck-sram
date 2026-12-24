module

public import FaestPotluckSRAM.MPCitHTranscriptSchedules
public import FaestPotluckSRAM.FaestPotluckSRAMFault

@[expose] public section

namespace FaestPotluckSRAM

open scoped BigOperators

theorem mpcit_store_all_ge_dp_optimal
    {m : ℕ} (d : ℕ) (a : Fin m → ℕ) (hle : ∀ i : Fin m, a i ≤ d) :
    (∑ i : Fin m, a i ≤ m * d) ∧
    ((∃ j : Fin m, a j < d) → ∑ i : Fin m, a i < m * d) :=
  PQCATG.MPCitHTranscriptSchedules.mpcit_store_all_ge_dp_optimal d a hle

theorem mpcit_vole_linear_check_preserved
    {N : ℕ} {R : Type*} [CommRing R] (u v w : Fin N → R) (Δ : R)
    (h : ∀ i : Fin N, v i = u i * Δ + w i) :
    (∑ i : Fin N, v i) = (∑ i : Fin N, u i) * Δ + (∑ i : Fin N, w i) :=
  PQCATG.MPCitHTranscriptSchedules.mpcit_vole_linear_check_preserved u v w Δ h

theorem faest_presignature_reuse_key_recovery
    {R : Type*} [CommRing R]
    (r k c₁ c₂ z₁ z₂ u : R)
    (h₁ : z₁ = r + c₁ * k)
    (h₂ : z₂ = r + c₂ * k)
    (hu : u * (c₁ - c₂) = 1) :
    (z₁ - z₂) * u = k :=
  PQCATG.FaestPotluckSRAMFault.faest_presignature_reuse_key_recovery r k c₁ c₂ z₁ z₂ u h₁ h₂ hu

theorem faest_single_fault_differential_leak
    {R : Type*} [CommRing R]
    (r c k z z' Δ : R)
    (hz : z = r + c * k)
    (hz' : z' = r + c * k + Δ) :
    z' - z = Δ :=
  PQCATG.FaestPotluckSRAMFault.faest_single_fault_differential_leak r c k z z' Δ hz hz'

theorem faest_potluck_offline_online_conservation
    (T_off T_on T_total : ℕ)
    (hcons : T_off + T_on = T_total)
    (hfast : 50 * T_on ≤ T_total) :
    49 * T_on ≤ T_off ∧ T_on ≤ T_total ∧ T_total - T_off = T_on :=
  PQCATG.FaestPotluckSRAMFault.faest_potluck_offline_online_conservation T_off T_on T_total hcons hfast

theorem ggm_depth_capacity_bound (d k : ℕ) (h : d < k) :
    2 ^ d < 2 ^ k :=
  PQCATG.FaestPotluckSRAMFault.ggm_depth_capacity_bound d k h

end FaestPotluckSRAM

end
