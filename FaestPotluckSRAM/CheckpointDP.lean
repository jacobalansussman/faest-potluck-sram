module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Exact Bellman Dynamic Programming for SRAM-Bounded Streaming Checkpointing

Models an `m`-stage streaming prover/verifier pipeline with per-stage checkpoint SRAM
footprint `sz i : ℕ` and recomputation cost `rc i : ℕ` under a hard SRAM budget `B : ℕ`.
Proves exact global optimality of the 0/1-knapsack Bellman recurrence `dpMinRecomp`
over all `2 ^ m` checkpoint subsets `S : Finset (Fin m)`.
-/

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

private lemma sum_map_castSucc (f : ℕ → ℕ) {m : ℕ} (T : Finset (Fin m)) :
    (∑ i ∈ T.map Fin.castSuccEmb, f i.val) = ∑ i ∈ T, f i.val := by
  simp [Finset.sum_map]

private lemma last_not_mem_map_castSucc {m : ℕ} (T : Finset (Fin m)) :
    Fin.last m ∉ T.map Fin.castSuccEmb := by
  simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  intro i _ h
  have := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at this
  omega

private lemma sdiff_map_castSucc {m : ℕ} (T : Finset (Fin m)) :
    (Finset.univ : Finset (Fin (m + 1))) \ (T.map Fin.castSuccEmb) =
      insert (Fin.last m) ((Finset.univ \ T).map Fin.castSuccEmb) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_map, Fin.castSuccEmb_apply]
  refine Fin.lastCases ?_ ?_ x
  · simp only [true_or, iff_true, not_exists, not_and]
    intro i _ h
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  · intro i
    constructor
    · intro hx
      right
      refine ⟨i, ?_, rfl⟩
      intro hi
      exact hx ⟨i, hi, rfl⟩
    · rintro (hlast | ⟨j, hj, hji⟩)
      · have := congrArg Fin.val hlast
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      · rintro ⟨k, hk, hki⟩
        have h1 : j = i := Fin.castSucc_injective m hji
        have h2 : k = i := Fin.castSucc_injective m hki
        subst h1; subst h2
        exact hj hk

private lemma sdiff_insert_last_map_castSucc {m : ℕ} (T : Finset (Fin m)) :
    (Finset.univ : Finset (Fin (m + 1))) \ insert (Fin.last m) (T.map Fin.castSuccEmb) =
      (Finset.univ \ T).map Fin.castSuccEmb := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_map, Fin.castSuccEmb_apply]
  refine Fin.lastCases ?_ ?_ x
  · simp only [true_or, not_true_eq_false, false_iff, not_exists, not_and]
    intro i _ h
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  · intro i
    constructor
    · intro hx
      refine ⟨i, ?_, rfl⟩
      intro hi
      exact hx (Or.inr ⟨i, hi, rfl⟩)
    · rintro ⟨j, hj, hji⟩ (hlast | ⟨k, hk, hki⟩)
      · have := congrArg Fin.val hlast
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      · have h1 : j = i := Fin.castSucc_injective m hji
        have h2 : k = i := Fin.castSucc_injective m hki
        subst h1; subst h2
        exact hj hk

private lemma sum_sdiff_map_castSucc (rc : ℕ → ℕ) {m : ℕ} (T : Finset (Fin m)) :
    (∑ i ∈ (Finset.univ : Finset (Fin (m + 1))) \ (T.map Fin.castSuccEmb), rc i.val) =
      rc m + ∑ i ∈ Finset.univ \ T, rc i.val := by
  rw [sdiff_map_castSucc, Finset.sum_insert (last_not_mem_map_castSucc (Finset.univ \ T)),
    sum_map_castSucc]
  simp

private lemma sum_sdiff_insert_last_map_castSucc (rc : ℕ → ℕ) {m : ℕ} (T : Finset (Fin m)) :
    (∑ i ∈ (Finset.univ : Finset (Fin (m + 1))) \ insert (Fin.last m) (T.map Fin.castSuccEmb),
      rc i.val) = ∑ i ∈ Finset.univ \ T, rc i.val := by
  rw [sdiff_insert_last_map_castSucc, sum_map_castSucc]

private lemma split_fin_succ {m : ℕ} (S : Finset (Fin (m + 1))) :
    let T : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.castSucc ∈ S)
    (Fin.last m ∈ S → S = insert (Fin.last m) (T.map Fin.castSuccEmb)) ∧
    (Fin.last m ∉ S → S = T.map Fin.castSuccEmb) := by
  intro T
  constructor
  · intro hlast
    ext x
    simp only [T, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.castSuccEmb_apply]
    refine Fin.lastCases ?_ ?_ x
    · simp [hlast]
    · intro i
      constructor
      · intro hi
        exact Or.inr ⟨i, hi, rfl⟩
      · rintro (h | ⟨j, hj, hji⟩)
        · have := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_last] at this
          omega
        · have : j = i := Fin.castSucc_injective m hji
          subst this
          exact hj
  · intro hlast
    ext x
    simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castSuccEmb_apply]
    refine Fin.lastCases ?_ ?_ x
    · simp only [hlast, false_iff, not_exists, not_and]
      intro i _ h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
    · intro i
      constructor
      · intro hi
        exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hji⟩
        have : j = i := Fin.castSucc_injective m hji
        subst this
        exact hj

/-- **Exact Global Optimality of Bellman Checkpointing DP:**
For every `m` streaming stages, SRAM capacity `B`, checkpoint sizes `sz`, and recomputation
costs `rc`:
1. There exists a feasible checkpoint subset `S : Finset (Fin m)` with total SRAM
   `∑ i ∈ S, sz i.val ≤ B` attaining exact recomputation cost `dpMinRecomp sz rc m B`.
2. Every feasible checkpoint subset `S : Finset (Fin m)` incurs recomputation cost at
   least `dpMinRecomp sz rc m B`. -/
theorem streaming_checkpoint_dp_optimal
    (sz rc : ℕ → ℕ) (m B : ℕ) :
    (∃ S : Finset (Fin m),
      (∑ i ∈ S, sz i.val) ≤ B ∧
      (∑ i ∈ Finset.univ \ S, rc i.val) = dpMinRecomp sz rc m B) ∧
    (∀ S : Finset (Fin m),
      (∑ i ∈ S, sz i.val) ≤ B →
      dpMinRecomp sz rc m B ≤ ∑ i ∈ Finset.univ \ S, rc i.val) := by
  induction m generalizing B with
  | zero =>
    refine ⟨⟨∅, by simp, by simp [dpMinRecomp]⟩, fun S _ => by simp [dpMinRecomp]⟩
  | succ m ih =>
    constructor
    · simp only [dpMinRecomp]
      by_cases hfit : sz m ≤ B
      · simp only [hfit, ↓reduceIte]
        by_cases hle : dpMinRecomp sz rc m (B - sz m) ≤ rc m + dpMinRecomp sz rc m B
        · rw [min_eq_left hle]
          obtain ⟨T, hTsz, hTrc⟩ := (ih (B - sz m)).1
          refine ⟨insert (Fin.last m) (T.map Fin.castSuccEmb), ?_, ?_⟩
          · rw [Finset.sum_insert (last_not_mem_map_castSucc T), sum_map_castSucc]
            simp only [Fin.val_last]
            omega
          · rw [sum_sdiff_insert_last_map_castSucc, hTrc]
        · rw [min_eq_right (Nat.le_of_not_ge hle)]
          obtain ⟨T, hTsz, hTrc⟩ := (ih B).1
          refine ⟨T.map Fin.castSuccEmb, ?_, ?_⟩
          · rw [sum_map_castSucc]
            exact hTsz
          · rw [sum_sdiff_map_castSucc, hTrc]
      · simp only [hfit, ↓reduceIte]
        obtain ⟨T, hTsz, hTrc⟩ := (ih B).1
        refine ⟨T.map Fin.castSuccEmb, ?_, ?_⟩
        · rw [sum_map_castSucc]
          exact hTsz
        · rw [sum_sdiff_map_castSucc, hTrc]
    · intro S hSsz
      set T : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.castSucc ∈ S)
      have hsplit := split_fin_succ S
      by_cases hlast : Fin.last m ∈ S
      · have hSeq : S = insert (Fin.last m) (T.map Fin.castSuccEmb) := hsplit.1 hlast
        rw [hSeq] at hSsz ⊢
        rw [Finset.sum_insert (last_not_mem_map_castSucc T), sum_map_castSucc] at hSsz
        simp only [Fin.val_last] at hSsz
        have hfit : sz m ≤ B := by omega
        have hTsz : (∑ i ∈ T, sz i.val) ≤ B - sz m := by omega
        have hTopt := (ih (B - sz m)).2 T hTsz
        rw [sum_sdiff_insert_last_map_castSucc]
        simp only [dpMinRecomp, hfit, ↓reduceIte]
        exact le_trans (min_le_left _ _) hTopt
      · have hSeq : S = T.map Fin.castSuccEmb := hsplit.2 hlast
        rw [hSeq] at hSsz ⊢
        rw [sum_map_castSucc] at hSsz
        have hTopt := (ih B).2 T hSsz
        rw [sum_sdiff_map_castSucc]
        simp only [dpMinRecomp]
        split_ifs
        · exact le_trans (min_le_right _ _) (Nat.add_le_add_left hTopt (rc m))
        · exact Nat.add_le_add_left hTopt (rc m)

end FaestPotluckSRAM

end
