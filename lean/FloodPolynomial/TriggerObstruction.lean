import FloodPolynomial.TriggerGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace FloodPolynomial

open SimpleGraph Papers.arxiv_2504_04233
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem ncard_nbr (v : V) : (G.neighborSet v).ncard = G.degree v := by
  rw [← card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card' (G.neighborSet v)]
  simp

private theorem mem_L {v : V} : v ∈ isolatedOrLeafFinset G ↔ G.degree v ≤ 1 := by
  rw [mem_isolatedOrLeafFinset, ← ncard_nbr, Set.ncard_le_one_iff_subsingleton]

private theorem tadj_iff {u v : V} :
    (triggerGraph G).Adj u v ↔ G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2 := by
  simp only [triggerGraph, ncard_nbr]

private theorem tdeg_eq_zero {v : V} (h : G.degree v ≠ 2) : (triggerGraph G).degree v = 0 := by
  have hempty : (triggerGraph G).neighborFinset v = ∅ := by
    ext w
    simp [tadj_iff, h]
  rw [← card_neighborFinset_eq_degree, hempty]
  rfl

private theorem tdeg_le_deg (v : V) : (triggerGraph G).degree v ≤ G.degree v :=
  degree_le_of_le (fun _ _ h => h.1)

private theorem tdeg_le_two (v : V) : (triggerGraph G).degree v ≤ 2 := by
  by_cases h : G.degree v = 2
  · exact h ▸ tdeg_le_deg G v
  · rw [tdeg_eq_zero G h]; omega

private theorem sum_tdeg : ∑ v, (triggerGraph G).degree v = 2 * (triggersFinset G).card := by
  rw [card_triggersFinset_eq_card_edgeFinset]
  exact (triggerGraph G).sum_degrees_eq_twice_card_edges

/-- If some vertex has degree at least three, and at most one vertex has degree at most one,
then the trigger count cannot be one less than the eligible count. -/
private theorem no_obstruction_big (hL : (isolatedOrLeafFinset G).card ≤ 1)
    (hbig : ∃ v, 3 ≤ G.degree v)
    (h : ((triggersFinset G).card : ℤ) = Fintype.card V - (isolatedOrLeafFinset G).card - 1) :
    False := by
  obtain ⟨v, hv⟩ := hbig
  have hvL : v ∉ isolatedOrLeafFinset G := fun hm => by have := (mem_L G).mp hm; omega
  let S : Finset V := (Finset.univ.erase v) \ isolatedOrLeafFinset G
  have hLsub : isolatedOrLeafFinset G ⊆ Finset.univ.erase v := fun w hw =>
    Finset.mem_erase.mpr ⟨fun hwv => hvL (hwv ▸ hw), Finset.mem_univ w⟩
  have hScard : S.card = Fintype.card V - 1 - (isolatedOrLeafFinset G).card := by
    simp only [S]
    rw [Finset.card_sdiff_of_subset hLsub, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]
  have hLle : (isolatedOrLeafFinset G).card ≤ Fintype.card V - 1 := by
    have := Finset.card_le_card hLsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at this
  have hsupp : ∀ w, w ∉ S → (triggerGraph G).degree w = 0 := by
    intro w hw
    apply tdeg_eq_zero
    intro h2
    apply hw
    simp only [S, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun hwv => ?_, fun hm => ?_⟩
    · subst hwv; omega
    · have := (mem_L G).mp hm; omega
  have hsum : ∑ w ∈ S, (triggerGraph G).degree w = 2 * (triggersFinset G).card := by
    rw [← sum_tdeg]
    exact Finset.sum_subset (Finset.subset_univ S) (fun w _ hw => hsupp w hw)
  have hFpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hsum2 : ∑ w ∈ S, (triggerGraph G).degree w = ∑ _w ∈ S, 2 := by
    rw [hsum, Finset.sum_const, smul_eq_mul, hScard]
    omega
  have hall := (Finset.sum_eq_sum_iff_of_le (fun w _ => tdeg_le_two G w)).mp hsum2
  -- pick a neighbor of `v` outside the low-degree set
  have hcardnb : 3 ≤ (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]; exact hv
  have hex : ∃ u ∈ G.neighborFinset v, u ∉ isolatedOrLeafFinset G := by
    by_contra hno
    push Not at hno
    have := Finset.card_le_card hno
    omega
  obtain ⟨u, hu, huL⟩ := hex
  have huv : G.Adj v u := (mem_neighborFinset _ _ _).mp hu
  have huS : u ∈ S := by
    simp only [S, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h' => G.ne_of_adj huv h'.symm, huL⟩
  have hu2 := hall u huS
  have hdu : G.degree u = 2 := by
    by_contra hne
    rw [tdeg_eq_zero G hne] at hu2
    omega
  have hsub : (triggerGraph G).neighborFinset u ⊆ G.neighborFinset u := by
    intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact ((tadj_iff G).mp hw).1
  have heq : (triggerGraph G).neighborFinset u = G.neighborFinset u := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hu2, hdu]
  have hvmem : v ∈ (triggerGraph G).neighborFinset u := by
    rw [heq, mem_neighborFinset]; exact huv.symm
  rw [mem_neighborFinset, tadj_iff] at hvmem
  omega

/-- If every vertex has degree at most two and at most one has degree at most one, then
the trigger count equals the eligible count. -/
private theorem trigger_eq_eligible_of_small (hL : (isolatedOrLeafFinset G).card ≤ 1)
    (hsmall : ∀ v, G.degree v ≤ 2) :
    (triggersFinset G).card + (isolatedOrLeafFinset G).card = Fintype.card V := by
  let A1 : Finset V := Finset.univ.filter (fun w => G.degree w = 1)
  let A2 : Finset V := Finset.univ.filter (fun w => ¬ G.degree w ≤ 1)
  have hdeg : ∑ w, G.degree w = A1.card + 2 * A2.card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    have := hsmall w
    split_ifs <;> omega
  have hpar : ∑ w, G.degree w = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hA1sub : A1 ⊆ isolatedOrLeafFinset G := fun w hw => by
    simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact (mem_L G).mpr (by omega)
  have hA1le := Finset.card_le_card hA1sub
  have hA1 : A1.card = 0 := by omega
  have hne1 : ∀ w, G.degree w ≠ 1 := by
    intro w hw
    have hmem : w ∈ A1 := by simp [A1, hw]
    rw [Finset.card_eq_zero] at hA1
    simp [hA1] at hmem
  have hadj2 : ∀ u v, G.Adj u v → G.degree u = 2 := by
    intro u v hadj
    have hpos := (G.degree_pos_iff_exists_adj u).mpr ⟨v, hadj⟩
    have := hsmall u
    have := hne1 u
    omega
  have htd : ∀ w, (triggerGraph G).degree w = G.degree w := by
    intro w
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1
    ext x
    rw [mem_neighborFinset, mem_neighborFinset, tadj_iff]
    constructor
    · exact fun h => h.1
    · intro hadj
      exact ⟨hadj, hadj2 w x hadj, hadj2 x w hadj.symm⟩
  have hsum := sum_tdeg G
  simp only [htd] at hsum
  have hLeq : isolatedOrLeafFinset G = Finset.univ.filter (fun w => G.degree w ≤ 1) := by
    ext w
    rw [mem_L]
    simp
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (fun w => G.degree w ≤ 1)
  rw [Finset.card_univ] at hcard
  have hA2 : A2.card = (Finset.univ.filter (fun w => ¬ G.degree w ≤ 1)).card := rfl
  rw [hLeq]
  omega

/-- Structural obstruction: a finite graph with at most one vertex of degree at most one cannot
have one fewer trigger than eligible vertices. -/
theorem triggers_ne_eligible_sub_one (hL : (isolatedOrLeafFinset G).card ≤ 1) :
    triggers G ≠ eligible G - 1 := by
  intro h
  unfold triggers eligible at h
  by_cases hbig : ∃ v, 3 ≤ G.degree v
  · exact no_obstruction_big G hL hbig (by omega)
  · push Not at hbig
    have := trigger_eq_eligible_of_small G hL (fun v => by have := hbig v; omega)
    omega

end FloodPolynomial
