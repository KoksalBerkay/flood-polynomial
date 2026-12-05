import FloodPolynomial.Source.Paths
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Abel

/- Adapted from Google DeepMind, formal-papers-2025, arxiv/2504.04233.
   The Lean source is distributed under Apache-2.0. The source paper is
   Saoub, Weselcouch, Wilhoit, and Wills, arXiv:2504.04233 (CC BY 4.0).
   Imports and selected proofs were adapted for Lean 4.31.
-/

namespace Papers.arxiv_2504_04233

open SimpleGraph


private lemma cycleGraph_adj_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).Adj v (v + 1) := by
  apply cycleGraph_adj'.mpr
  right
  rw [add_sub_cancel_left]
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)]

private lemma eq_add_one_or_eq_add_one_of_cycleGraph_adj {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {u v : Fin n} (h : (cycleGraph n).Adj u v) : v = u + 1 ∨ u = v + 1 := by
  have hval : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  rcases cycleGraph_adj'.mp h with h' | h'
  · right
    have he : u - v = 1 := Fin.ext (h'.trans hval.symm)
    simpa [add_comm] using (sub_eq_iff_eq_add.mp he)
  · left
    have he : v - u = 1 := Fin.ext (h'.trans hval.symm)
    simpa [add_comm] using (sub_eq_iff_eq_add.mp he)

private lemma cycleGraph_degree_eq_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

/-- Proposition (Section 4.2): every pair of adjacent vertices in `SimpleGraph.cycleGraph n`
(`3 ≤ n`) forms a trigger. -/
theorem every_adj_pair_isTrigger_cycleGraph {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (h : (cycleGraph n).Adj u v) : IsTrigger (cycleGraph n) {u, v} :=
  isTrigger_pair_iff_degree_eq_two.mpr
    ⟨(cycleGraph n).ne_of_adj h, h, cycleGraph_degree_eq_two hn u, cycleGraph_degree_eq_two hn v⟩

/-- The **cycle flood property** on a subset `C : Set (Fin n)`: every pair of adjacent vertices in
`SimpleGraph.cycleGraph n` intersects `C`. -/
def HasCycleFloodProperty {n : ℕ} (C : Set (Fin n)) : Prop :=
  ∀ u v : Fin n, (cycleGraph n).Adj u v → u ∈ C ∨ v ∈ C

lemma hasCycleFloodProperty_def {n : ℕ} (C : Set (Fin n)) :
    HasCycleFloodProperty C = (∀ u v : Fin n, (cycleGraph n).Adj u v → u ∈ C ∨ v ∈ C) := rfl

@[grind =] lemma hasCycleFloodProperty_iff {n : ℕ} {C : Set (Fin n)} :
    HasCycleFloodProperty C ↔ ∀ u v : Fin n, (cycleGraph n).Adj u v → u ∈ C ∨ v ∈ C := Iff.rfl

/-- `C` satisfies `HasCycleFloodProperty` iff `Cᶜ` is an independent set of
`SimpleGraph.cycleGraph n`. -/
theorem hasCycleFloodProperty_iff_isIndepSet_compl {n : ℕ} {C : Set (Fin n)} :
    HasCycleFloodProperty C ↔ (cycleGraph n).IsIndepSet Cᶜ := by
  rw [hasCycleFloodProperty_iff, isIndepSet_iff]
  constructor
  · intro h u hu v hv _ hadj
    exact (h u v hadj).elim hu hv
  · intro h u v hadj
    by_contra hnot
    rw [not_or] at hnot
    exact h hnot.1 hnot.2 ((cycleGraph n).ne_of_adj hadj) hadj

/-- For `3 ≤ n`, `HasCycleFloodProperty C` holds iff `Cᶜ` contains no trigger of `cycleGraph n`. -/
theorem hasCycleFloodProperty_iff_no_trigger_compl {n : ℕ} (hn : 3 ≤ n) {C : Set (Fin n)} :
    HasCycleFloodProperty C ↔
      ∀ S : Finset (Fin n), IsTrigger (cycleGraph n) S → ¬ ((S : Set (Fin n)) ⊆ Cᶜ) := by
  classical
  constructor
  · intro hC S hS hsub
    obtain ⟨u, v, _, rfl, hadj, _, _⟩ := isTrigger_iff.mp hS
    have hu : u ∈ Cᶜ := hsub (by simp)
    have hv : v ∈ Cᶜ := hsub (by simp)
    exact (hC u v hadj).elim hu hv
  · intro hnot u v hadj
    have htrig := every_adj_pair_isTrigger_cycleGraph hn hadj
    by_contra huv
    rw [not_or] at huv
    refine hnot {u, v} htrig ?_
    rintro w hw
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> simp [huv.1, huv.2]

private lemma cycleGraph_add_one_ne_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    v + 1 ≠ v - 1 := by
  intro h
  have h11 : (1 + 1 : Fin n) = 0 := by
    calc (1 + 1 : Fin n) = (v + 1) - (v - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h
  have hval := congrArg Fin.val h11
  have h1v : ((1 : Fin n) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [Fin.val_add, h1v, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma cycleGraph_adj_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).Adj v (v - 1) := by
  simpa [sub_add_cancel] using (cycleGraph_adj_add_one hn (v - 1)).symm

/-- For `3 ≤ n`, `HasCycleFloodProperty C` holds iff every consecutive pair `{i, i + 1}`
intersects `C`. -/
theorem hasCycleFloodProperty_iff_add_one {n : ℕ} (hn : 3 ≤ n) {C : Set (Fin n)} :
    HasCycleFloodProperty C ↔ ∀ i : Fin n, i ∈ C ∨ i + ⟨1, by omega⟩ ∈ C := by
  have : NeZero n := ⟨by omega⟩
  have h1 : ∀ hlt, (⟨1, hlt⟩ : Fin n) = 1 :=
    fun _ ↦ Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  simp_rw [h1]
  refine ⟨fun h i ↦ h i (i + 1) (cycleGraph_adj_add_one hn i), fun h u v hadj ↦ ?_⟩
  rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj hn hadj with rfl | rfl
  · exact h u
  · exact (h v).symm

/-- Lemma `\label{cycleflood}` (trigger-free complement form): for `3 ≤ n`, a subset `C` floods
`cycleGraph n` iff `Cᶜ` contains no trigger. -/
theorem isFloodingCascadeSet_cycleGraph_iff_no_trigger_compl {n : ℕ} (hn : 3 ≤ n)
    {C : Set (Fin n)} :
    IsFloodingCascadeSet (cycleGraph n) C ↔
      ∀ S : Finset (Fin n), IsTrigger (cycleGraph n) S → ¬ ((S : Set (Fin n)) ⊆ Cᶜ) := by
  constructor
  · intro hflood S hS hsub
    exact not_isFloodingCascadeSet_of_isTrigger hS (Set.subset_compl_iff_disjoint_right.mp hsub)
      hflood
  · intro hnot
    have hcy : HasCycleFloodProperty C := (hasCycleFloodProperty_iff_no_trigger_compl hn).mpr hnot
    rw [← isFloodingCascadeSet_cascadeStep_iff]
    suffices hstep : cascadeStep (cycleGraph n) C = Set.univ by
      rw [hstep]; exact isFloodingCascadeSet_univ _
    have : NeZero n := ⟨by omega⟩
    ext v
    simp only [Set.mem_univ, iff_true, mem_cascadeStep]
    by_cases hv : v ∈ C
    · exact Or.inl hv
    · refine Or.inr ⟨v - 1, (hcy v (v - 1) (cycleGraph_adj_sub_one hn v)).resolve_left hv,
        v + 1, (hcy v (v + 1) (cycleGraph_adj_add_one hn v)).resolve_left hv,
        (cycleGraph_add_one_ne_sub_one hn v).symm,
        cycleGraph_adj_sub_one hn v, cycleGraph_adj_add_one hn v⟩

/-- Lemma `\label{cycleflood}` (`HasCycleFloodProperty` form): for `3 ≤ n`, `C` floods
`SimpleGraph.cycleGraph n` iff `HasCycleFloodProperty C`. -/
theorem isFloodingCascadeSet_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) {C : Set (Fin n)} :
    IsFloodingCascadeSet (cycleGraph n) C ↔ HasCycleFloodProperty C :=
  (isFloodingCascadeSet_cycleGraph_iff_no_trigger_compl hn).trans
    (hasCycleFloodProperty_iff_no_trigger_compl hn).symm

/-- Lemma `\label{cycleflood}` (independent-set complement form): for `3 ≤ n`, `C` floods
`SimpleGraph.cycleGraph n` iff `Cᶜ` is an independent set of `SimpleGraph.cycleGraph n`. -/
theorem isFloodingCascadeSet_cycleGraph_iff_isIndepSet_compl {n : ℕ} (hn : 3 ≤ n)
    {C : Set (Fin n)} :
    IsFloodingCascadeSet (cycleGraph n) C ↔ (cycleGraph n).IsIndepSet Cᶜ :=
  (isFloodingCascadeSet_cycleGraph_iff hn).trans hasCycleFloodProperty_iff_isIndepSet_compl

/-- For `3 ≤ n`, `C` floods `SimpleGraph.cycleGraph n` iff
`∀ i : Fin n, i ∈ C ∨ i + ⟨1, by omega⟩ ∈ C`. -/
theorem isFloodingCascadeSet_cycleGraph_iff_add_one {n : ℕ} (hn : 3 ≤ n) {C : Set (Fin n)} :
    IsFloodingCascadeSet (cycleGraph n) C ↔ ∀ i : Fin n, i ∈ C ∨ i + ⟨1, by omega⟩ ∈ C :=
  (isFloodingCascadeSet_cycleGraph_iff hn).trans (hasCycleFloodProperty_iff_add_one hn)

section CycleRecurrence

/-- Base case of Theorem `\label{Cycle polynomial}`: $F_{O_3}(x) = x^3 + 3x^2$. -/
theorem floodPolynomial_cycleGraph_three :
    floodPolynomial (cycleGraph 3) = Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 := by
  have hc : ∀ k, floodCount (cycleGraph 3) k = ((Finset.univ.filter fun C : Finset (Fin 3) ↦
      cascadeFinsetSeq (cycleGraph 3) C 3 = Finset.univ ∧ C.card = k)).card := fun k ↦ by
    rw [floodCount_def, floodFinsets_eq_filter, Fintype.card_fin, Finset.filter_filter]
  have h0 : floodCount (cycleGraph 3) 0 = 0 := by rw [hc]; decide
  have h1 : floodCount (cycleGraph 3) 1 = 0 := by rw [hc]; decide
  have h2 : floodCount (cycleGraph 3) 2 = 3 := by rw [hc]; decide
  have h3 : floodCount (cycleGraph 3) 3 = 1 := by rw [hc]; decide
  rw [floodPolynomial_eq_sum_range, Fintype.card_fin]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, Nat.cast_zero,
    Nat.cast_ofNat, Nat.cast_one, map_zero, map_ofNat, map_one]; ring

private def cycleCastSuccEmb (n : ℕ) : Fin n ↪ Fin (n + 1) :=
  Fin.castLEEmb (Nat.le_succ n)

private def cycleCastAddTwoEmb (n : ℕ) : Fin n ↪ Fin (n + 2) :=
  Fin.castLEEmb (Nat.le_add_right n 2)

private lemma mem_floodFinsets_cycleGraph_iff_fin {n : ℕ} (hn : 3 ≤ n) (C : Finset (Fin n)) :
    C ∈ floodFinsets (cycleGraph n) ↔ ∀ i : Fin n, i ∈ C ∨ i + ⟨1, by omega⟩ ∈ C := by
  rw [mem_floodFinsets, isFloodingCascadeSet_cycleGraph_iff_add_one hn]
  simp only [Finset.mem_coe]

private lemma mem_floodFinsets_cycleGraph_iff_nat {n : ℕ} (hn : 3 ≤ n) (C : Finset (Fin n)) :
    C ∈ floodFinsets (cycleGraph n) ↔
      (⟨0, by omega⟩ ∈ C ∨ ⟨n - 1, by omega⟩ ∈ C) ∧
        ∀ (i : ℕ) (hi : i + 1 < n), ⟨i, by omega⟩ ∈ C ∨ ⟨i + 1, hi⟩ ∈ C := by
  rw [mem_floodFinsets_cycleGraph_iff_fin hn]
  have : NeZero n := ⟨by omega⟩
  have h1 : ∀ hlt, (⟨1, hlt⟩ : Fin n) = 1 :=
    fun _ ↦ Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  simp_rw [h1]
  have h1v : ((1 : Fin n) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  constructor
  · intro h
    refine ⟨(h ⟨n - 1, by omega⟩).symm.imp (fun h0 ↦ ?_) id, fun i hi ↦ ?_⟩
    · have hadd : (⟨n - 1, by omega⟩ : Fin n) + 1 = ⟨0, by omega⟩ := Fin.ext <| by
        rw [Fin.val_add, h1v]
        dsimp only
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rwa [hadd] at h0
    · have hadd : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, hi⟩ := Fin.ext <| by
        rw [Fin.val_add, h1v]
        exact Nat.mod_eq_of_lt hi
      simpa [hadd] using h ⟨i, by omega⟩
  · rintro ⟨hwrap, hcon⟩ ⟨i, hi⟩
    by_cases hi1 : i + 1 < n
    · have hadd : (⟨i, hi⟩ : Fin n) + 1 = ⟨i + 1, hi1⟩ := Fin.ext <| by
        rw [Fin.val_add, h1v]
        exact Nat.mod_eq_of_lt hi1
      simpa [hadd] using hcon i hi1
    · have hilast : (⟨i, hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hadd : (⟨i, hi⟩ : Fin n) + 1 = ⟨0, by omega⟩ := Fin.ext <| by
        rw [Fin.val_add, h1v]
        dsimp only
        rw [show i + 1 = n by omega, Nat.mod_self]
      rw [hadd, hilast]
      exact hwrap.symm

private def glueCycleLast (n : ℕ) (D : Finset (Fin (n + 1))) : Finset (Fin (n + 2)) :=
  insert ⟨n + 1, by omega⟩ (D.map (cycleCastSuccEmb (n + 1)))

private lemma card_glueCycleLast (n : ℕ) (D : Finset (Fin (n + 1))) :
    (glueCycleLast n D).card = D.card + 1 := by
  have hnot : (⟨n + 1, by omega⟩ : Fin (n + 2)) ∉ D.map (cycleCastSuccEmb (n + 1)) := by
    simp only [Finset.mem_map, cycleCastSuccEmb, Fin.castLEEmb_apply, not_exists, not_and]
    intro y _ hy
    have hv := congrArg Fin.val hy; dsimp at hv; have := y.isLt; omega
  rw [glueCycleLast, Finset.card_insert_of_notMem hnot, Finset.card_map]

private lemma mem_glueCycleLast_lt {n : ℕ} {D : Finset (Fin (n + 1))} {i : ℕ} (hi : i < n + 1) :
    (⟨i, by omega⟩ : Fin (n + 2)) ∈ glueCycleLast n D ↔ (⟨i, hi⟩ : Fin (n + 1)) ∈ D := by
  rw [glueCycleLast, Finset.mem_insert, Finset.mem_map]
  refine ⟨?_, fun h ↦ Or.inr ⟨⟨i, hi⟩, h, rfl⟩⟩
  rintro (hlast | ⟨y, hy, heq⟩)
  · have hv := congrArg Fin.val hlast; dsimp at hv; omega
  · exact (Fin.ext (by simpa [cycleCastSuccEmb] using congrArg Fin.val heq) :
      y = ⟨i, hi⟩) ▸ hy

private lemma glueCycleLast_injective (n : ℕ) : Function.Injective (glueCycleLast n) := by
  intro D₁ D₂ heq
  ext ⟨i, hi⟩
  rw [← mem_glueCycleLast_lt hi, heq, mem_glueCycleLast_lt hi]

private def glueCycleTwoLast (n : ℕ) (D : Finset (Fin n)) : Finset (Fin (n + 2)) :=
  insert ⟨n + 1, by omega⟩ (D.map (cycleCastAddTwoEmb n))

private lemma card_glueCycleTwoLast (n : ℕ) (D : Finset (Fin n)) :
    (glueCycleTwoLast n D).card = D.card + 1 := by
  have hnot : (⟨n + 1, by omega⟩ : Fin (n + 2)) ∉ D.map (cycleCastAddTwoEmb n) := by
    simp only [Finset.mem_map, cycleCastAddTwoEmb, Fin.castLEEmb_apply, not_exists, not_and]
    intro y _ hy
    have hv := congrArg Fin.val hy; dsimp at hv; have := y.isLt; omega
  rw [glueCycleTwoLast, Finset.card_insert_of_notMem hnot, Finset.card_map]

private lemma mem_glueCycleTwoLast_lt {n : ℕ} {D : Finset (Fin n)} {i : ℕ} (hi : i < n) :
    (⟨i, by omega⟩ : Fin (n + 2)) ∈ glueCycleTwoLast n D ↔ (⟨i, hi⟩ : Fin n) ∈ D := by
  rw [glueCycleTwoLast, Finset.mem_insert, Finset.mem_map]
  refine ⟨?_, fun h ↦ Or.inr ⟨⟨i, hi⟩, h, rfl⟩⟩
  rintro (hlast | ⟨y, hy, heq⟩)
  · have hv := congrArg Fin.val hlast; dsimp at hv; omega
  · exact (Fin.ext (by simpa [cycleCastAddTwoEmb] using congrArg Fin.val heq) :
      y = ⟨i, hi⟩) ▸ hy

private lemma glueCycleTwoLast_injective (n : ℕ) : Function.Injective (glueCycleTwoLast n) := by
  intro D₁ D₂ heq
  ext ⟨i, hi⟩
  rw [← mem_glueCycleTwoLast_lt hi, heq, mem_glueCycleTwoLast_lt hi]

private def glueCyclePrev (n : ℕ) (D : Finset (Fin n)) : Finset (Fin (n + 2)) :=
  insert ⟨n, by omega⟩ (D.map (cycleCastAddTwoEmb n))

private lemma card_glueCyclePrev (n : ℕ) (D : Finset (Fin n)) :
    (glueCyclePrev n D).card = D.card + 1 := by
  have hnot : (⟨n, by omega⟩ : Fin (n + 2)) ∉ D.map (cycleCastAddTwoEmb n) := by
    simp only [Finset.mem_map, cycleCastAddTwoEmb, Fin.castLEEmb_apply, not_exists, not_and]
    intro y _ hy
    have hv := congrArg Fin.val hy; dsimp at hv; have := y.isLt; omega
  rw [glueCyclePrev, Finset.card_insert_of_notMem hnot, Finset.card_map]

private lemma mem_glueCyclePrev_lt {n : ℕ} {D : Finset (Fin n)} {i : ℕ} (hi : i < n) :
    (⟨i, by omega⟩ : Fin (n + 2)) ∈ glueCyclePrev n D ↔ (⟨i, hi⟩ : Fin n) ∈ D := by
  rw [glueCyclePrev, Finset.mem_insert, Finset.mem_map]
  refine ⟨?_, fun h ↦ Or.inr ⟨⟨i, hi⟩, h, rfl⟩⟩
  rintro (hprev | ⟨y, hy, heq⟩)
  · have hv := congrArg Fin.val hprev; dsimp at hv; omega
  · exact (Fin.ext (by simpa [cycleCastAddTwoEmb] using congrArg Fin.val heq) :
      y = ⟨i, hi⟩) ▸ hy

private lemma glueCyclePrev_injective (n : ℕ) : Function.Injective (glueCyclePrev n) := by
  intro D₁ D₂ heq
  ext ⟨i, hi⟩
  rw [← mem_glueCyclePrev_lt hi, heq, mem_glueCyclePrev_lt hi]

private lemma floodFinsets_cycleGraph_add_two_case1 {n : ℕ} (hn : 3 ≤ n) :
    ((floodFinsets (cycleGraph (n + 2))).filter fun C : Finset (Fin (n + 2)) ↦
      ⟨n + 1, by omega⟩ ∈ C ∧ ⟨n, by omega⟩ ∉ C ∧ ⟨0, by omega⟩ ∉ C) =
      ((floodFinsets (cycleGraph n)).filter fun D : Finset (Fin n) ↦
        ⟨0, by omega⟩ ∉ D).image (glueCycleTwoLast n) := by
  ext C
  simp only [Finset.mem_filter, Finset.mem_image, mem_floodFinsets_cycleGraph_iff_nat hn,
    mem_floodFinsets_cycleGraph_iff_nat (show 3 ≤ n + 2 by omega)]
  constructor
  · rintro ⟨⟨hwrap, hcon⟩, hlast, hnprev, hn0⟩
    refine ⟨Finset.univ.filter fun x : Fin n ↦
        (⟨x, by have := x.isLt; omega⟩ : Fin (n + 2)) ∈ C,
      ⟨⟨Or.inr <| Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcon (n - 1) (by omega)).resolve_right
          fun h ↦ hnprev ((Fin.ext (by dsimp; omega) :
            (⟨n - 1 + 1, by omega⟩ : Fin (n + 2)) = ⟨n, by omega⟩) ▸ h)⟩,
        fun i hi ↦ by simpa using hcon i (by omega)⟩,
        by simpa [show (⟨0, by omega⟩ : Fin (n + 2)) = 0 from rfl] using hn0⟩, ?_⟩
    ext ⟨i, hi⟩
    by_cases hilast : i = n + 1
    · subst hilast; simp [glueCycleTwoLast, hlast]
    · by_cases hiprev : i = n
      · subst hiprev
        simp only [glueCycleTwoLast, Finset.mem_insert, Finset.mem_map, cycleCastAddTwoEmb,
          Fin.castLEEmb_apply]
        refine ⟨?_, fun hc ↦ (hnprev hc).elim⟩
        rintro (h1 | ⟨y, _, hy⟩)
        · have hv := congrArg Fin.val h1; dsimp at hv; omega
        · have hv := congrArg Fin.val hy; dsimp at hv; have := y.isLt; omega
      · rw [mem_glueCycleTwoLast_lt (by omega)]; simp
  · rintro ⟨D, ⟨⟨hwrap, hcon⟩, hn0⟩, rfl⟩
    have hn1 : (⟨n - 1, by omega⟩ : Fin n) ∈ D := hwrap.resolve_left hn0
    refine ⟨⟨Or.inr (Finset.mem_insert_self _ _), fun i hi ↦ ?_⟩,
      Finset.mem_insert_self _ _, ?_, ?_⟩
    · by_cases hi1 : i + 1 < n
      · exact (hcon i hi1).imp (mem_glueCycleTwoLast_lt (by omega)).mpr
          (mem_glueCycleTwoLast_lt hi1).mpr
      · by_cases hi2 : i + 1 = n
        · have heq : (⟨i, by omega⟩ : Fin (n + 2)) = ⟨n - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          exact Or.inl (heq ▸ (mem_glueCycleTwoLast_lt (by omega)).mpr hn1)
        · have heq : (⟨i + 1, hi⟩ : Fin (n + 2)) = ⟨n + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          exact Or.inr (heq ▸ Finset.mem_insert_self _ _)
    · simp only [glueCycleTwoLast, Finset.mem_insert, Finset.mem_map, cycleCastAddTwoEmb,
        Fin.castLEEmb_apply, not_or]
      refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega, ?_⟩
      rintro ⟨y, _, hy⟩; have hv := congrArg Fin.val hy; dsimp at hv; have := y.isLt; omega
    · rwa [mem_glueCycleTwoLast_lt (by omega)]

private lemma floodFinsets_cycleGraph_add_two_case2 {n : ℕ} (hn : 3 ≤ n) :
    ((floodFinsets (cycleGraph (n + 2))).filter fun C : Finset (Fin (n + 2)) ↦
      ⟨n + 1, by omega⟩ ∈ C ∧ (⟨n, by omega⟩ ∈ C ∨ ⟨0, by omega⟩ ∈ C)) =
      (floodFinsets (cycleGraph (n + 1))).image (glueCycleLast n) := by
  ext C
  simp only [Finset.mem_filter, Finset.mem_image,
    mem_floodFinsets_cycleGraph_iff_nat (show 3 ≤ n + 1 by omega),
    mem_floodFinsets_cycleGraph_iff_nat (show 3 ≤ n + 2 by omega)]
  constructor
  · rintro ⟨⟨_, hcon⟩, hlast, hprev_or_0⟩
    refine ⟨Finset.univ.filter fun x : Fin (n + 1) ↦
        (⟨x, by have := x.isLt; omega⟩ : Fin (n + 2)) ∈ C,
      ⟨hprev_or_0.symm.imp (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
        fun i hi ↦ by simpa using hcon i (by omega)⟩, ?_⟩
    ext ⟨i, hi⟩
    by_cases hilast : i = n + 1
    · subst hilast; simp [glueCycleLast, hlast]
    · rw [mem_glueCycleLast_lt (by omega)]; simp
  · rintro ⟨D, ⟨hwrap, hcon⟩, rfl⟩
    refine ⟨⟨Or.inr (Finset.mem_insert_self _ _), fun i hi ↦ ?_⟩,
      Finset.mem_insert_self _ _, ?_⟩
    · by_cases hi1 : i + 1 < n + 1
      · exact (hcon i hi1).imp (mem_glueCycleLast_lt (by omega)).mpr (mem_glueCycleLast_lt hi1).mpr
      · have heq : (⟨i + 1, hi⟩ : Fin (n + 2)) = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact Or.inr (heq ▸ Finset.mem_insert_self _ _)
    · exact hwrap.symm.imp (mem_glueCycleLast_lt (by omega)).mpr
        (mem_glueCycleLast_lt (by omega)).mpr

private lemma floodFinsets_cycleGraph_add_two_case3 {n : ℕ} (hn : 3 ≤ n) :
    ((floodFinsets (cycleGraph (n + 2))).filter fun C : Finset (Fin (n + 2)) ↦
      ⟨n + 1, by omega⟩ ∉ C) =
      ((floodFinsets (cycleGraph n)).filter fun D : Finset (Fin n) ↦
        ⟨0, by omega⟩ ∈ D).image (glueCyclePrev n) := by
  ext C
  simp only [Finset.mem_filter, Finset.mem_image, mem_floodFinsets_cycleGraph_iff_nat hn,
    mem_floodFinsets_cycleGraph_iff_nat (show 3 ≤ n + 2 by omega)]
  constructor
  · rintro ⟨⟨hwrap, hcon⟩, hnlast⟩
    have h0 : (⟨0, by omega⟩ : Fin (n + 2)) ∈ C := hwrap.resolve_right hnlast
    have hprev : (⟨n, by omega⟩ : Fin (n + 2)) ∈ C :=
      (hcon n (by omega)).resolve_right fun h ↦ hnlast h
    refine ⟨Finset.univ.filter fun x : Fin n ↦
        (⟨x, by have := x.isLt; omega⟩ : Fin (n + 2)) ∈ C,
      ⟨⟨Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩),
        fun i hi ↦ by simpa using hcon i (by omega)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩, ?_⟩
    ext ⟨i, hi⟩
    by_cases hilast : i = n + 1
    · subst hilast
      simp only [glueCyclePrev, Finset.mem_insert, Finset.mem_map, cycleCastAddTwoEmb,
        Fin.castLEEmb_apply]
      refine ⟨?_, fun hc ↦ (hnlast hc).elim⟩
      rintro (hprev_eq | ⟨y, _, hy⟩)
      · have hv := congrArg Fin.val hprev_eq; dsimp at hv; omega
      · have hv := congrArg Fin.val hy; dsimp at hv; have := y.isLt; omega
    · by_cases hiprev : i = n
      · subst hiprev; simp [glueCyclePrev, hprev]
      · rw [mem_glueCyclePrev_lt (by omega)]; simp
  · rintro ⟨D, ⟨⟨_, hcon⟩, h0⟩, rfl⟩
    refine ⟨⟨Or.inl ((mem_glueCyclePrev_lt (by omega)).mpr h0), fun i hi ↦ ?_⟩, ?_⟩
    · by_cases hi1 : i + 1 < n
      · exact (hcon i hi1).imp (mem_glueCyclePrev_lt (by omega)).mpr
          (mem_glueCyclePrev_lt hi1).mpr
      · by_cases hi2 : i + 1 = n
        · have heq : (⟨i + 1, hi⟩ : Fin (n + 2)) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
          exact Or.inr (heq ▸ Finset.mem_insert_self _ _)
        · have heq : (⟨i, by omega⟩ : Fin (n + 2)) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
          exact Or.inl (heq ▸ Finset.mem_insert_self _ _)
    · simp only [glueCyclePrev, Finset.mem_insert, Finset.mem_map, cycleCastAddTwoEmb,
        Fin.castLEEmb_apply, not_or]
      refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega, ?_⟩
      rintro ⟨y, _, hy⟩; have hv := congrArg Fin.val hy; dsimp at hv; have := y.isLt; omega

/-- Theorem `\label{Cycle polynomial}` (recurrence): for `3 ≤ n`,
$F_{O_{n + 2}}(x) = x \cdot F_{O_{n + 1}}(x) + x \cdot F_{O_n}(x)$. -/
theorem floodPolynomial_cycleGraph_add_two {n : ℕ} (hn : 3 ≤ n) :
    floodPolynomial (cycleGraph (n + 2)) =
      Polynomial.X * floodPolynomial (cycleGraph (n + 1)) +
        Polynomial.X * floodPolynomial (cycleGraph n) := by
  let F := floodFinsets (cycleGraph (n + 2))
  let F12 := F.filter fun C : Finset (Fin (n + 2)) ↦ ⟨n + 1, by omega⟩ ∈ C
  let F3 := F.filter fun C : Finset (Fin (n + 2)) ↦ ⟨n + 1, by omega⟩ ∉ C
  let F1 := F12.filter fun C : Finset (Fin (n + 2)) ↦
    ⟨n, by omega⟩ ∉ C ∧ ⟨0, by omega⟩ ∉ C
  let F2 := F12.filter fun C : Finset (Fin (n + 2)) ↦
    ¬ (⟨n, by omega⟩ ∉ C ∧ ⟨0, by omega⟩ ∉ C)
  have hF1_eq : F1 = F.filter fun C : Finset (Fin (n + 2)) ↦
      ⟨n + 1, by omega⟩ ∈ C ∧ ⟨n, by omega⟩ ∉ C ∧ ⟨0, by omega⟩ ∉ C := by
    ext C; simp only [F1, F12, Finset.mem_filter]; tauto
  have hF2_eq : F2 = F.filter fun C : Finset (Fin (n + 2)) ↦
      ⟨n + 1, by omega⟩ ∈ C ∧ (⟨n, by omega⟩ ∈ C ∨ ⟨0, by omega⟩ ∈ C) := by
    ext C; simp only [F2, F12, Finset.mem_filter, not_and, not_not, Decidable.imp_iff_not_or]
    tauto
  have hsum1 : ∑ C ∈ F1, (Polynomial.X : Polynomial ℤ) ^ C.card =
      Polynomial.X * ∑ D ∈ (floodFinsets (cycleGraph n)).filter
        (fun D : Finset (Fin n) ↦ ⟨0, by omega⟩ ∉ D), (Polynomial.X : Polynomial ℤ) ^ D.card := by
    rw [hF1_eq, floodFinsets_cycleGraph_add_two_case1 hn,
      Finset.sum_image fun _ _ _ _ h ↦ glueCycleTwoLast_injective n h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ ↦ by rw [card_glueCycleTwoLast, pow_succ']
  have hsum2 : ∑ C ∈ F2, (Polynomial.X : Polynomial ℤ) ^ C.card =
      Polynomial.X * floodPolynomial (cycleGraph (n + 1)) := by
    rw [hF2_eq, floodFinsets_cycleGraph_add_two_case2 hn,
      Finset.sum_image fun _ _ _ _ h ↦ glueCycleLast_injective n h,
      floodPolynomial_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ ↦ by rw [card_glueCycleLast, pow_succ']
  have hsum3 : ∑ C ∈ F3, (Polynomial.X : Polynomial ℤ) ^ C.card =
      Polynomial.X * ∑ D ∈ (floodFinsets (cycleGraph n)).filter
        (fun D : Finset (Fin n) ↦ ⟨0, by omega⟩ ∈ D), (Polynomial.X : Polynomial ℤ) ^ D.card := by
    rw [show F3 = F.filter fun C : Finset (Fin (n + 2)) ↦ ⟨n + 1, by omega⟩ ∉ C from rfl,
      floodFinsets_cycleGraph_add_two_case3 hn,
      Finset.sum_image fun _ _ _ _ h ↦ glueCyclePrev_injective n h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ ↦ by rw [card_glueCyclePrev, pow_succ']
  let S₀ : Polynomial ℤ := ∑ D ∈ (floodFinsets (cycleGraph n)).filter
    (fun D : Finset (Fin n) ↦ ⟨0, by omega⟩ ∉ D), (Polynomial.X : Polynomial ℤ) ^ D.card
  let S₁ : Polynomial ℤ := ∑ D ∈ (floodFinsets (cycleGraph n)).filter
    (fun D : Finset (Fin n) ↦ ⟨0, by omega⟩ ∈ D), (Polynomial.X : Polynomial ℤ) ^ D.card
  have hsplit_F : floodPolynomial (cycleGraph (n + 2)) =
      ∑ C ∈ F1, (Polynomial.X : Polynomial ℤ) ^ C.card +
        ∑ C ∈ F2, (Polynomial.X : Polynomial ℤ) ^ C.card +
        ∑ C ∈ F3, (Polynomial.X : Polynomial ℤ) ^ C.card := by
    rw [floodPolynomial_def,
      ← Finset.sum_filter_add_sum_filter_not F (fun C : Finset (Fin (n + 2)) ↦
        ⟨n + 1, by omega⟩ ∈ C),
      ← Finset.sum_filter_add_sum_filter_not F12 (fun C : Finset (Fin (n + 2)) ↦
        ⟨n, by omega⟩ ∉ C ∧ ⟨0, by omega⟩ ∉ C)]
  have hsplit_n : floodPolynomial (cycleGraph n) = S₀ + S₁ := by
    rw [floodPolynomial_def]
    have h := (Finset.sum_filter_add_sum_filter_not (floodFinsets (cycleGraph n))
      (fun D : Finset (Fin n) ↦ ⟨0, by omega⟩ ∉ D)
      (f := fun D : Finset (Fin n) ↦ (Polynomial.X : Polynomial ℤ) ^ D.card)).symm
    refine h.trans (congrArg (S₀ + ·) ?_)
    congr 1
    ext D
    simp
  rw [hsplit_F, hsum1, hsum2, hsum3]
  have hgoal : Polynomial.X * S₀ + Polynomial.X * floodPolynomial (cycleGraph (n + 1)) +
      Polynomial.X * S₁ =
    Polynomial.X * floodPolynomial (cycleGraph (n + 1)) +
      Polynomial.X * (S₀ + S₁) := by ring
  rw [← hsplit_n] at hgoal
  exact hgoal

/-- Theorem `\label{Cycle polynomial}` (subtraction-indexed form): for `5 ≤ n`,
$F_{O_n}(x) = x \cdot F_{O_{n - 1}}(x) + x \cdot F_{O_{n - 2}}(x)$. -/
theorem floodPolynomial_cycleGraph_rec {n : ℕ} (hn : 5 ≤ n) :
    floodPolynomial (cycleGraph n) =
      Polynomial.X * floodPolynomial (cycleGraph (n - 1)) +
        Polynomial.X * floodPolynomial (cycleGraph (n - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  exact floodPolynomial_cycleGraph_add_two (n := k + 3) (by omega)

end CycleRecurrence

theorem card_floodFinsets_cycleGraph_four : (floodFinsets (cycleGraph 4)).card = 7 := by
  rw [floodFinsets_eq_filter]; decide

/-- The flood polynomial of `SimpleGraph.cycleGraph 4` is $x^4 + 4x^3 + 2x^2$. -/
theorem floodPolynomial_cycleGraph_four :
    floodPolynomial (cycleGraph 4) =
      Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 := by
  have hc : ∀ k, floodCount (cycleGraph 4) k =
      ((Finset.univ.filter fun C : Finset (Fin 4) ↦
        cascadeFinsetSeq (cycleGraph 4) C 4 = Finset.univ ∧ C.card = k)).card := fun k ↦ by
    rw [floodCount_def, floodFinsets_eq_filter, Fintype.card_fin, Finset.filter_filter]
  have h0 : floodCount (cycleGraph 4) 0 = 0 := by rw [hc]; decide
  have h1 : floodCount (cycleGraph 4) 1 = 0 := by rw [hc]; decide
  have h2 : floodCount (cycleGraph 4) 2 = 2 := by rw [hc]; decide
  have h3 : floodCount (cycleGraph 4) 3 = 4 := by rw [hc]; decide
  have h4 : floodCount (cycleGraph 4) 4 = 1 := by rw [hc]; decide
  rw [floodPolynomial_eq_sum_range, Fintype.card_fin]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, Nat.cast_zero,
    Nat.cast_ofNat, Nat.cast_one, map_zero, map_ofNat, map_one]; ring


end Papers.arxiv_2504_04233
