module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# VOLE Polynomial-Hash Aggregation Soundness and Presignature-Reuse Key Extraction

Over any field `K` and transcript length `N`:
1. Completeness: valid per-coordinate VOLE relations `q i = v i + u i * Δ` satisfy the
   polynomial-hash aggregation check for every Fiat–Shamir challenge `χ : K`.
2. Soundness: if any coordinate `i : Fin N` violates `q i = v i + u i * Δ`, then at most
   `N - 1` challenges `χ` in any finite challenge set `S : Finset K` pass the aggregated
   check (proved via `Polynomial.card_roots'`).
3. Presignature-reuse extraction: reusing a linear presignature mask `r` across two
   distinct challenges `c₁ ≠ c₂` recovers the secret key `k = (z₁ - z₂) / (c₁ - c₂)`.
-/

namespace FaestPotluckSRAM

open scoped BigOperators

private lemma eval_finset_sum_poly {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Polynomial K) (χ : K) :
    (∑ i ∈ s, f i).eval χ = ∑ i ∈ s, (f i).eval χ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma coeff_finset_sum_poly {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Polynomial K) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma vole_diff_poly_eval {K : Type*} [Field K] {N : ℕ}
    (Δ : K) (u v q : Fin N → K) (χ : K) :
    (∑ i : Fin N, Polynomial.C (q i - (v i + u i * Δ)) * Polynomial.X ^ i.val).eval χ =
      (∑ i : Fin N, q i * χ ^ i.val) - (∑ i : Fin N, (v i + u i * Δ) * χ ^ i.val) := by
  rw [eval_finset_sum_poly]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    sub_mul, Finset.sum_sub_distrib]

private lemma vole_diff_poly_coeff_lt {K : Type*} [Field K] {N : ℕ}
    (Δ : K) (u v q : Fin N → K) (j : Fin N) :
    (∑ i : Fin N, Polynomial.C (q i - (v i + u i * Δ)) * Polynomial.X ^ i.val).coeff j.val =
      q j - (v j + u j * Δ) := by
  rw [coeff_finset_sum_poly]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hval : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    simp [hval]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma vole_diff_poly_coeff_ge {K : Type*} [Field K] {N : ℕ}
    (Δ : K) (u v q : Fin N → K) {k : ℕ} (hk : N ≤ k) :
    (∑ i : Fin N, Polynomial.C (q i - (v i + u i * Δ)) * Polynomial.X ^ i.val).coeff k = 0 := by
  rw [coeff_finset_sum_poly]
  apply Finset.sum_eq_zero
  intro i _
  rw [Polynomial.coeff_C_mul_X_pow]
  have hne : k ≠ i.val := by omega
  simp [hne]

/-- **VOLE Polynomial-Hash Aggregation Soundness & Presignature-Reuse Extraction:**
Over any field `K` with decidable equality and any vector length `N`:
1. If `q i = v i + u i * Δ` for all `i : Fin N`, the polynomial-hash check holds for all `χ : K`.
2. If `q i ≠ v i + u i * Δ` for some `i : Fin N`, then for every finite challenge set
   `S : Finset K`, at most `N - 1` challenges `χ ∈ S` satisfy the aggregated polynomial check.
3. Reusing a mask `r` across distinct challenges `c₁ ≠ c₂` yields `(z₁ - z₂) / (c₁ - c₂) = k`. -/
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
  refine ⟨?_, ?_, ?_⟩
  · intro hvalid χ
    exact Finset.sum_congr rfl (fun i _ => by rw [hvalid i])
  · rintro ⟨i₀, hi₀⟩ S
    let P : Polynomial K :=
      ∑ i : Fin N, Polynomial.C (q i - (v i + u i * Δ)) * Polynomial.X ^ i.val
    have hP_ne : P ≠ 0 := by
      intro hzero
      have hc := vole_diff_poly_coeff_lt Δ u v q i₀
      rw [show (∑ i : Fin N, Polynomial.C (q i - (v i + u i * Δ)) * Polynomial.X ^ i.val) = P
        from rfl, hzero, Polynomial.coeff_zero] at hc
      exact hi₀ (sub_eq_zero.mp hc.symm)
    have hNpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
    have hdeg : P.natDegree ≤ N - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      exact vole_diff_poly_coeff_ge Δ u v q (by omega)
    have hsub :
        S.filter (fun χ =>
          ∑ i : Fin N, q i * χ ^ i.val = ∑ i : Fin N, (v i + u i * Δ) * χ ^ i.val) ⊆
          P.roots.toFinset := by
      intro χ hχ
      have heq := (Finset.mem_filter.mp hχ).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      rw [show P = ∑ i : Fin N, Polynomial.C (q i - (v i + u i * Δ)) * Polynomial.X ^ i.val
        from rfl, vole_diff_poly_eval, heq, sub_self]
    calc
      (S.filter (fun χ =>
          ∑ i : Fin N, q i * χ ^ i.val = ∑ i : Fin N, (v i + u i * Δ) * χ ^ i.val)).card
          ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ N - 1 := hdeg
  · intro r k c₁ c₂ z₁ z₂ h₁ h₂ hc
    have hsub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
    rw [h₁, h₂]
    field_simp [hsub]
    ring

end FaestPotluckSRAM

end
