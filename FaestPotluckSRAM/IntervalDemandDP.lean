module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Exact Primal–Dual Optimality of the Interval-Demand Streaming Allocation DP

For any non-negative interval demand function `w : ℕ → ℕ → ℕ` on `0 ≤ i < j ≤ m`,
defines the `O(m^2)` longest-path prefix potential `intervalDP w j` and proves:
1. Primal interval feasibility of the telescoping allocation
   `a t := intervalDP w (t + 1) - intervalDP w t` with exact total cost `intervalDP w m`.
2. Existence of a strictly increasing disjoint-interval dual chain `0 = i_0 < ... < i_r = m`
   whose total demand equals `intervalDP w m`.
3. Exact global minimax optimality: every non-negative interval-feasible allocation `b`
   has total cost at least `intervalDP w m`.
-/

namespace FaestPotluckSRAM

open scoped BigOperators

/-- Forward `O(m^2)` longest-path prefix potential for interval demand matrix `w`:
`intervalDP w 0 = 0`, and `intervalDP w (j + 1) = max_{0 ≤ i ≤ j} (intervalDP w i + w i (j + 1))`. -/
def intervalDP (w : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    (Finset.univ : Finset (Fin (j + 1))).sup (fun i => intervalDP w i.val + w i.val (j + 1))
termination_by j => j
decreasing_by exact i.isLt

private lemma intervalDP_ge_add (w : ℕ → ℕ → ℕ) {i j : ℕ} (hij : i < j) :
    intervalDP w i + w i j ≤ intervalDP w j := by
  cases j with
  | zero => omega
  | succ k =>
    rw [intervalDP]
    exact Finset.le_sup (f := fun t : Fin (k + 1) => intervalDP w t.val + w t.val (k + 1))
      (Finset.mem_univ (⟨i, hij⟩ : Fin (k + 1)))

private lemma intervalDP_step_mono (w : ℕ → ℕ → ℕ) (t : ℕ) :
    intervalDP w t ≤ intervalDP w (t + 1) := by
  have h := intervalDP_ge_add w (Nat.lt_add_one t)
  omega

private lemma intervalDP_mono (w : ℕ → ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    intervalDP w i ≤ intervalDP w j := by
  induction hij with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (intervalDP_step_mono w _)

private lemma sum_Ico_intervalDP_diff (w : ℕ → ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    (∑ t ∈ Finset.Ico i j, (intervalDP w (t + 1) - intervalDP w t)) =
      intervalDP w j - intervalDP w i := by
  induction hij with
  | refl => simp
  | step hle ih =>
    rename_i k
    change (∑ t ∈ Finset.Ico i (k + 1), (intervalDP w (t + 1) - intervalDP w t)) =
      intervalDP w (k + 1) - intervalDP w i
    rw [Finset.sum_Ico_succ_top hle, ih]
    have h1 : intervalDP w i ≤ intervalDP w k := intervalDP_mono w hle
    have h2 : intervalDP w k ≤ intervalDP w (k + 1) := intervalDP_step_mono w k
    omega

private lemma sum_Ico_zero_eq_sum_fin (f : ℕ → ℕ) (m : ℕ) :
    (∑ t ∈ Finset.Ico 0 m, f t) = ∑ t : Fin m, f t.val := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (Nat.zero_le k), ih, Fin.sum_univ_castSucc]
    simp

private lemma intervalDP_exists_pred (w : ℕ → ℕ → ℕ) (j : ℕ) :
    ∃ i < j + 1, intervalDP w (j + 1) = intervalDP w i + w i (j + 1) := by
  have hne : (Finset.univ : Finset (Fin (j + 1))).Nonempty :=
    ⟨⟨0, Nat.zero_lt_succ j⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, heq⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (j + 1))) hne
      (fun t => intervalDP w t.val + w t.val (j + 1))
  refine ⟨i.val, i.isLt, ?_⟩
  rw [intervalDP]
  exact heq

private lemma pairwise_append_singleton_of_getLast {l : List ℕ} {a b : ℕ}
    (hp : l.Pairwise (· < ·)) (hlast : l.getLast? = some a) (hab : a < b) :
    (l ++ [b]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨hp, List.pairwise_singleton _ _, ?_⟩
  intro x hx y hy
  simp only [List.mem_singleton] at hy
  subst hy
  have hle : x ≤ a := by
    induction l with
    | nil => simp at hlast
    | cons h t ih =>
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        simp only [List.mem_singleton] at hx
        omega
      | cons h2 t2 =>
        rw [List.pairwise_cons] at hp
        simp only [List.getLast?_cons_cons] at hlast
        rcases List.mem_cons.mp hx with rfl | hxt
        · have ha_mem : a ∈ h2 :: t2 := List.mem_of_getLast? hlast
          exact Nat.le_of_lt (hp.1 a ha_mem)
        · exact ih hp.2 hlast hxt
  omega

private lemma zipWith_tail_append_singleton (w : ℕ → ℕ → ℕ) (l : List ℕ) (a b : ℕ)
    (hlast : l.getLast? = some a) :
    ((l ++ [b]).zipWith w (l ++ [b]).tail).sum = (l.zipWith w l.tail).sum + w a b := by
  induction l with
  | nil => simp at hlast
  | cons h t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp
    | cons h2 t2 =>
      simp only [List.getLast?_cons_cons] at hlast
      have hih := ih hlast
      simp only [List.cons_append, List.tail_cons, List.zipWith_cons_cons, List.sum_cons] at hih ⊢
      omega

private lemma exists_dual_chain (w : ℕ → ℕ → ℕ) (m : ℕ) :
    ∃ pts : List ℕ,
      pts.Pairwise (· < ·) ∧
      pts.head? = some 0 ∧
      pts.getLast? = some m ∧
      (pts.zipWith w pts.tail).sum = intervalDP w m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      exact ⟨[0], List.pairwise_singleton _ _, rfl, rfl, by simp [intervalDP]⟩
    | succ k =>
      obtain ⟨i, hi, heq⟩ := intervalDP_exists_pred w k
      obtain ⟨pts, hpair, hhead, hlast, hsum⟩ := ih i hi
      refine ⟨pts ++ [k + 1], pairwise_append_singleton_of_getLast hpair hlast hi, ?_, ?_, ?_⟩
      · cases pts with
        | nil => simp at hhead
        | cons x xs =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          simp [hhead]
      · simp
      · rw [zipWith_tail_append_singleton w pts i (k + 1) hlast, hsum, ← heq]

private lemma dual_chain_le_sum_Ico (w : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (m : ℕ)
    (hfeas : ∀ i j : ℕ, i < j → j ≤ m → w i j ≤ ∑ t ∈ Finset.Ico i j, b t)
    (pts : List ℕ) (a : ℕ)
    (hpair : pts.Pairwise (· < ·))
    (hhead : pts.head? = some a)
    (hlast : pts.getLast? = some m) :
    (pts.zipWith w pts.tail).sum ≤ ∑ t ∈ Finset.Ico a m, b t := by
  induction pts generalizing a with
  | nil => simp at hhead
  | cons x xs ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp
    | cons y ys =>
      rw [List.pairwise_cons] at hpair
      simp only [List.getLast?_cons_cons] at hlast
      have hxy : x < y := hpair.1 y (List.mem_cons_self)
      have hym : y ≤ m := by
        have hm_mem : m ∈ y :: ys := List.mem_of_getLast? hlast
        rcases List.mem_cons.mp hm_mem with rfl | hm_ys
        · exact le_refl _
        · exact Nat.le_of_lt ((List.pairwise_cons.mp hpair.2).1 m hm_ys)
      have hstep : w x y ≤ ∑ t ∈ Finset.Ico x y, b t := hfeas x y hxy hym
      have hrest : ((y :: ys).zipWith w ys).sum ≤ ∑ t ∈ Finset.Ico y m, b t :=
        ih y hpair.2 rfl hlast
      simp only [List.tail_cons, List.zipWith_cons_cons, List.sum_cons]
      have hconsec :
          (∑ t ∈ Finset.Ico x y, b t) + (∑ t ∈ Finset.Ico y m, b t) =
            ∑ t ∈ Finset.Ico x m, b t :=
        Finset.sum_Ico_consecutive b (Nat.le_of_lt hxy) hym
      omega

/-- **Exact Primal–Dual Optimality of the Interval-Demand Streaming Allocation DP:**
For every interval demand matrix `w : ℕ → ℕ → ℕ` and horizon `m : ℕ`, the telescoping
allocation `a t := intervalDP w (t + 1) - intervalDP w t` satisfies:
1. Total allocation equals `intervalDP w m`.
2. Primal feasibility: for every `0 ≤ i < j ≤ m`, `w i j ≤ ∑ t ∈ Ico i j, a t`.
3. Dual certificate: there exists a strictly increasing chain `0 = i_0 < ... < i_r = m`
   partitioning `[0, m)` whose interval demands sum to `intervalDP w m`.
4. Global minimax optimality: every interval-feasible allocation `b : ℕ → ℕ` satisfies
   `intervalDP w m ≤ ∑ t : Fin m, b t.val`. -/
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sum_Ico_zero_eq_sum_fin (fun t => intervalDP w (t + 1) - intervalDP w t),
      sum_Ico_intervalDP_diff w (Nat.zero_le m)]
    simp [intervalDP]
  · intro i j hij _
    rw [sum_Ico_intervalDP_diff w (Nat.le_of_lt hij)]
    have hge := intervalDP_ge_add w hij
    omega
  · exact exists_dual_chain w m
  · intro b hfeas
    obtain ⟨pts, hpair, hhead, hlast, hsum⟩ := exists_dual_chain w m
    have hle := dual_chain_le_sum_Ico w b m hfeas pts 0 hpair hhead hlast
    rw [sum_Ico_zero_eq_sum_fin] at hle
    omega

end FaestPotluckSRAM

end
