module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin

/-!
# Palomar Challenge — Exact Streaming Checkpointing DP, Interval-Demand Primal–Dual Optimality,
Binary GGM Copath Minimality, and VOLE Polynomial-Hash Soundness

Standalone challenge interface importing only Mathlib.
The `sorry` proofs belong exclusively to this challenge interface file.
-/

@[expose] public section

namespace FaestPotluckSRAM

open scoped BigOperators

/-- Bellman 0/1 dynamic program returning the minimum total recomputation cost over the
first `k` streaming stages subject to a cumulative checkpoint SRAM budget `B`. -/
def dpMinRecomp (sz rc : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, B =>
    if sz k ≤ B then
      min (dpMinRecomp sz rc k (B - sz k)) (rc k + dpMinRecomp sz rc k B)
    else
      rc k + dpMinRecomp sz rc k B

/-- Forward `O(m^2)` longest-path prefix potential for interval demand matrix `w`:
`intervalDP w 0 = 0`, and `intervalDP w (j + 1) = max_{0 ≤ i ≤ j} (intervalDP w i + w i (j + 1))`. -/
def intervalDP (w : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    (Finset.univ : Finset (Fin (j + 1))).sup (fun i => intervalDP w i.val + w i.val (j + 1))
termination_by j => j
decreasing_by exact i.isLt

/-- A leaf `x : Fin d → Bool` lies in the binary GGM subtree specified by prefix `p`
if `x` agrees with `p.2` on the first `p.1.val` bits. -/
def ggmMatches {d : ℕ} (p : (k : Fin (d + 1)) × (Fin k.val → Bool)) (x : Fin d → Bool) : Prop :=
  ∀ i : Fin p.1.val,
    x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ p.1.isLt)⟩ = p.2 i

/-- The `i`-th sibling subtree along the copath to `target : Fin d → Bool`: agrees with
`target` on the first `i.val` bits and flips bit `i`. -/
def ggmCopath (d : ℕ) (target : Fin d → Bool) (i : Fin d) :
    (k : Fin (d + 1)) × (Fin k.val → Bool) :=
  ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, fun j =>
    if h : j.val < i.val then
      target ⟨j.val, Nat.lt_trans h i.isLt⟩
    else
      !(target i)⟩

theorem streaming_checkpoint_dp_optimal
    (sz rc : ℕ → ℕ) (m B : ℕ) :
    (∃ S : Finset (Fin m),
      (∑ i ∈ S, sz i.val) ≤ B ∧
      (∑ i ∈ Finset.univ \ S, rc i.val) = dpMinRecomp sz rc m B) ∧
    (∀ S : Finset (Fin m),
      (∑ i ∈ S, sz i.val) ≤ B →
      dpMinRecomp sz rc m B ≤ ∑ i ∈ Finset.univ \ S, rc i.val) := by
  sorry

theorem interval_demand_dp_primal_dual_optimal
    (w : ℕ → ℕ → ℕ) (m : ℕ) :
    ((∑ t : Fin m, (intervalDP w (t.val + 1) - intervalDP w t.val)) = intervalDP w m) ∧
    (∀ i j : ℕ, i < j → j ≤ m →
      w i j ≤ ∑ t ∈ Finset.Ico i j, (intervalDP w (t + 1) - intervalDP w t)) ∧
    (∃ pts : List ℕ,
      pts.Pairwise (· < ·) ∧
      pts.head? = some 0 ∧
      pts.getLast? = some m ∧
      (pts.zipWith w pts.tail).sum = intervalDP w m) ∧
    (∀ b : ℕ → ℕ,
      (∀ i j : ℕ, i < j → j ≤ m → w i j ≤ ∑ t ∈ Finset.Ico i j, b t) →
      intervalDP w m ≤ ∑ t : Fin m, b t.val) := by
  sorry

theorem ggm_copath_unique_and_minimal
    (d : ℕ) (target : Fin d → Bool) :
    (∀ i : Fin d, ¬ ggmMatches (ggmCopath d target i) target) ∧
    (∀ x : Fin d → Bool, x ≠ target → ∃! i : Fin d, ggmMatches (ggmCopath d target i) x) ∧
    (∀ C : Finset ((k : Fin (d + 1)) × (Fin k.val → Bool)),
      (∀ p ∈ C, ¬ ggmMatches p target) →
      (∀ x : Fin d → Bool, x ≠ target → ∃ p ∈ C, ggmMatches p x) →
      d ≤ C.card) := by
  sorry

theorem vole_poly_hash_soundness_and_reuse
    {K : Type*} [Field K] [DecidableEq K] {N : ℕ}
    (Δ : K) (u v q : Fin N → K) :
    ((∀ i : Fin N, q i = v i + u i * Δ) →
      ∀ χ : K, ∑ i : Fin N, q i * χ ^ i.val = ∑ i : Fin N, (v i + u i * Δ) * χ ^ i.val) ∧
    ((∃ i : Fin N, q i ≠ v i + u i * Δ) →
      ∀ S : Finset K,
        (S.filter (fun χ =>
          ∑ i : Fin N, q i * χ ^ i.val = ∑ i : Fin N, (v i + u i * Δ) * χ ^ i.val)).card ≤
          N - 1) ∧
    (∀ r k c₁ c₂ z₁ z₂ : K,
      z₁ = r + c₁ * k → z₂ = r + c₂ * k → c₁ ≠ c₂ → (z₁ - z₂) / (c₁ - c₂) = k) := by
  sorry

end FaestPotluckSRAM

end
