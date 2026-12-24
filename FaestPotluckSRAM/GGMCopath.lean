module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Binary GGM Seed Tree: Exact Copath Uniqueness and Punctured-Opening Minimality

Models a depth-`d` binary Goldreich–Goldwasser–Micali (GGM) seed tree with leaf indices
`Fin d → Bool` and internal subtree prefixes `(k : Fin (d + 1)) × (Fin k.val → Bool)`.
Proves:
1. The `d` copath sibling subtrees `ggmCopath d target i` avoid `target` and uniquely
   cover every non-target leaf `x ≠ target`.
2. Information-theoretic minimality: EVERY finite collection `C` of subtree prefixes
   avoiding `target` and covering all leaves `x ≠ target` satisfies `d ≤ C.card`.
-/

namespace FaestPotluckSRAM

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

private lemma ggmCopath_not_matches_target (d : ℕ) (target : Fin d → Bool) (i : Fin d) :
    ¬ ggmMatches (ggmCopath d target i) target := by
  intro h
  have hlast := h ⟨i.val, Nat.lt_succ_self i.val⟩
  simp only [ggmCopath, lt_self_iff_false, ↓reduceDIte] at hlast
  cases hti : target i <;> simp [hti] at hlast

private lemma ggmCopath_unique_cover (d : ℕ) (target x : Fin d → Bool) (hne : x ≠ target) :
    ∃! i : Fin d, ggmMatches (ggmCopath d target i) x := by
  classical
  have hex : ∃ j : Fin d, x j ≠ target j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let S : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => x j ≠ target j)
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let i : Fin d := S.min' hSne
  have hi_mem : i ∈ S := Finset.min'_mem S hSne
  have hi_ne : x i ≠ target i := (Finset.mem_filter.mp hi_mem).2
  refine ⟨i, ?_, ?_⟩
  · intro j
    simp only [ggmCopath]
    split_ifs with hlt
    · by_contra hdiff
      have hj_mem : (⟨j.val, Nat.lt_trans hlt i.isLt⟩ : Fin d) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩
      have hle : i ≤ ⟨j.val, Nat.lt_trans hlt i.isLt⟩ := Finset.min'_le S _ hj_mem
      exact Nat.not_le_of_gt hlt hle
    · have hj_eq : j.val = i.val := by omega
      have hfin : (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ (Nat.succ_lt_succ i.isLt))⟩ : Fin d) = i :=
        Fin.ext hj_eq
      rw [hfin]
      cases hxi : x i <;> cases hti : target i <;> simp_all
  · intro k hk
    by_contra hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have h1 := hk ⟨k.val, Nat.lt_succ_self k.val⟩
      simp only [ggmCopath, lt_self_iff_false, ↓reduceDIte] at h1
      have hkx : x k ≠ target k := by
        cases htk : target k <;> simp [h1, htk]
      have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkx⟩
      have hle : i ≤ k := Finset.min'_le S k hk_mem
      exact not_lt_of_ge hle hlt
    · have hgtv : i.val < k.val := hgt
      have h1 := hk ⟨i.val, Nat.lt_succ_of_lt hgtv⟩
      simp only [ggmCopath, hgtv, ↓reduceDIte] at h1
      exact hi_ne h1

private def shrinkPrefix {d : ℕ}
    (p : (k : Fin (d + 2)) × (Fin k.val → Bool)) :
    (k : Fin (d + 1)) × (Fin k.val → Bool) :=
  if h : 0 < p.1.val then
    let k' : ℕ := p.1.val - 1
    have hk' : k' < d + 1 := by have := p.1.isLt; omega
    ⟨⟨k', hk'⟩, fun j : Fin k' => p.2 ⟨j.val + 1, by have := j.isLt; omega⟩⟩
  else
    ⟨⟨0, Nat.zero_lt_succ d⟩, Fin.elim0⟩

private lemma shrinkPrefix_eq {d : ℕ}
    (p : (k : Fin (d + 2)) × (Fin k.val → Bool)) (hp0 : 0 < p.1.val) :
    shrinkPrefix p =
      ⟨⟨p.1.val - 1, by have := p.1.isLt; omega⟩,
        fun j : Fin (p.1.val - 1) => p.2 ⟨j.val + 1, by have := j.isLt; omega⟩⟩ := by
  simp [shrinkPrefix, hp0]

private lemma ggm_punctured_cover_lower_bound :
    ∀ (d : ℕ) (target : Fin d → Bool)
      (C : Finset ((k : Fin (d + 1)) × (Fin k.val → Bool))),
      (∀ p ∈ C, ¬ ggmMatches p target) →
      (∀ x : Fin d → Bool, x ≠ target → ∃ p ∈ C, ggmMatches p x) →
      d ≤ C.card
  | 0, _, _, _, _ => Nat.zero_le _
  | d + 1, target, C, havoid, hcover => by
    classical
    have hpos : ∀ p ∈ C, 0 < p.1.val := by
      intro p hp
      by_contra h0
      have hz : p.1.val = 0 := by omega
      apply havoid p hp
      intro i
      have hi := i.isLt
      omega
    let C_same := C.filter (fun p => ∃ h : 0 < p.1.val, p.2 ⟨0, h⟩ = target 0)
    let C_diff := C.filter (fun p => ∃ h : 0 < p.1.val, p.2 ⟨0, h⟩ = !(target 0))
    have hdisj : Disjoint C_same C_diff := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨_, hpos1, heq1⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, hpos2, heq2⟩ := Finset.mem_filter.mp h2
      rw [heq1] at heq2
      cases ht0 : target 0 <;> simp [ht0] at heq2
    have hsub : C_same ∪ C_diff ⊆ C := by
      intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    have hcard_split : C_same.card + C_diff.card ≤ C.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    have hdiff_pos : 1 ≤ C_diff.card := by
      let x_flip : Fin (d + 1) → Bool := Fin.cons (!(target 0)) (fun i => target i.succ)
      have hxne : x_flip ≠ target := by
        intro heq
        have h0 := congrFun heq 0
        simp only [x_flip, Fin.cons_zero] at h0
        cases ht0 : target 0 <;> simp [ht0] at h0
      obtain ⟨p, hpC, hpm⟩ := hcover x_flip hxne
      have hp0 : 0 < p.1.val := hpos p hpC
      have hpdiff : p ∈ C_diff := by
        refine Finset.mem_filter.mpr ⟨hpC, hp0, ?_⟩
        have hm0 := hpm ⟨0, hp0⟩
        simpa [x_flip] using hm0.symm
      exact Finset.card_pos.mpr ⟨p, hpdiff⟩
    let tailTarget : Fin d → Bool := fun i => target i.succ
    let C' := C_same.image shrinkPrefix
    have havoid' : ∀ q ∈ C', ¬ ggmMatches q tailTarget := by
      intro q hq hqm
      obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hpC, hp0, hpbit0⟩ := Finset.mem_filter.mp hpS
      rw [shrinkPrefix_eq p hp0] at hqm
      dsimp only [ggmMatches] at hqm
      apply havoid p hpC
      intro i
      by_cases hi0 : i.val = 0
      · have hfin0 : i = ⟨0, hp0⟩ := Fin.ext hi0
        subst hfin0
        exact hpbit0.symm
      · have hi_lt : i.val < p.1.val := i.isLt
        have hqm_j := hqm ⟨i.val - 1, by omega⟩
        have hidx1 : (⟨i.val - 1 + 1, by omega⟩ : Fin p.1.val) = i :=
          Fin.ext (by show i.val - 1 + 1 = i.val; omega)
        have hidx2 :
            (⟨i.val - 1, Nat.lt_of_lt_of_le (show i.val - 1 < p.1.val - 1 by omega)
              (Nat.le_of_lt_succ (by have := p.1.isLt; omega))⟩ : Fin d).succ =
              ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ p.1.isLt)⟩ :=
          Fin.ext (by simp; omega)
        rw [hidx1] at hqm_j
        simpa only [tailTarget, hidx2] using hqm_j
    have hcover' : ∀ y : Fin d → Bool, y ≠ tailTarget → ∃ q ∈ C', ggmMatches q y := by
      intro y hyne
      let x : Fin (d + 1) → Bool := Fin.cons (target 0) y
      have hxne : x ≠ target := by
        intro heq
        apply hyne
        funext i
        have hi := congrFun heq i.succ
        simpa [x, tailTarget] using hi
      obtain ⟨p, hpC, hpm⟩ := hcover x hxne
      have hp0 : 0 < p.1.val := hpos p hpC
      have hpsame : p ∈ C_same := by
        refine Finset.mem_filter.mpr ⟨hpC, hp0, ?_⟩
        have hm0 := hpm ⟨0, hp0⟩
        simpa [x] using hm0.symm
      refine ⟨shrinkPrefix p, Finset.mem_image_of_mem shrinkPrefix hpsame, ?_⟩
      rw [shrinkPrefix_eq p hp0]
      dsimp only [ggmMatches]
      intro j
      have hj : j.val < p.1.val - 1 := j.isLt
      have hm := hpm ⟨j.val + 1, by omega⟩
      have hidx : (⟨j.val, Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ (by have := p.1.isLt; omega))⟩ : Fin d).succ =
          ⟨j.val + 1, Nat.lt_of_lt_of_le (show j.val + 1 < p.1.val by omega) (Nat.le_of_lt_succ p.1.isLt)⟩ :=
        Fin.ext rfl
      simpa only [x, ← hidx, Fin.cons_succ] using hm
    have hih : d ≤ C'.card := ggm_punctured_cover_lower_bound d tailTarget C' havoid' hcover'
    have himg : C'.card ≤ C_same.card := Finset.card_image_le
    omega

/-- **Binary GGM Seed-Tree Copath Uniqueness & Punctured-Opening Minimality:**
For every tree depth `d` and hidden challenge leaf `target : Fin d → Bool`:
1. None of the `d` copath sibling subtrees `ggmCopath d target i` covers `target`.
2. Every non-target leaf `x ≠ target` belongs to a unique copath subtree.
3. Information-theoretic minimality: every finite set `C` of subtree prefixes avoiding
   `target` and covering all `x ≠ target` has cardinality at least `d`. -/
theorem ggm_copath_unique_and_minimal
    (d : ℕ) (target : Fin d → Bool) :
    (∀ i : Fin d, ¬ ggmMatches (ggmCopath d target i) target) ∧
    (∀ x : Fin d → Bool, x ≠ target → ∃! i : Fin d, ggmMatches (ggmCopath d target i) x) ∧
    (∀ C : Finset ((k : Fin (d + 1)) × (Fin k.val → Bool)),
      (∀ p ∈ C, ¬ ggmMatches p target) →
      (∀ x : Fin d → Bool, x ≠ target → ∃ p ∈ C, ggmMatches p x) →
      d ≤ C.card) :=
  ⟨ggmCopath_not_matches_target d target,
   ggmCopath_unique_cover d target,
   fun C havoid hcover => ggm_punctured_cover_lower_bound d target C havoid hcover⟩

end FaestPotluckSRAM

end
