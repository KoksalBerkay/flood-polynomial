import FloodPolynomial.CycleComponents
import FloodPolynomial.Source.Polynomial
import Mathlib.Data.List.Sort
import Mathlib.Logic.Equiv.Set

namespace FloodPolynomial

open SimpleGraph
open Papers.arxiv_2504_04233

/-- The vertex type of a disjoint union of cycles with prescribed lengths. -/
def CycleVertices : List ℕ → Type
  | [] => Fin 0
  | k :: ks => Fin k ⊕ CycleVertices ks

instance cycleVerticesFintype (ks : List ℕ) : Fintype (CycleVertices ks) :=
  match ks with
  | [] => (inferInstance : Fintype (Fin 0))
  | _ :: ks => @instFintypeSum _ _ inferInstance (cycleVerticesFintype ks)

/-- The graph with one cycle of each listed size. -/
def cycleUnion : (ks : List ℕ) → SimpleGraph (CycleVertices ks)
  | [] => ⊥
  | k :: ks => cycleGraph k ⊕g cycleUnion ks

@[simp] theorem card_cycleVertices (ks : List ℕ) : Fintype.card (CycleVertices ks) = ks.sum := by
  induction ks with
  | nil => exact Fintype.card_fin 0
  | cons k ks ih =>
    change Fintype.card (Fin k ⊕ CycleVertices ks) = k + ks.sum
    rw [Fintype.card_sum, Fintype.card_fin, ih]

@[simp] theorem cycleUnion_sourcePolynomial (ks : List ℕ) :
    Papers.arxiv_2504_04233.floodPolynomial (cycleUnion ks) =
      (ks.map (fun k => Papers.arxiv_2504_04233.floodPolynomial (cycleGraph k))).prod := by
  induction ks with
  | nil =>
    change Papers.arxiv_2504_04233.floodPolynomial (⊥ : SimpleGraph (Fin 0)) = 1
    simp
  | cons k ks ih =>
    change Papers.arxiv_2504_04233.floodPolynomial (cycleGraph k ⊕g cycleUnion ks) = _
    rw [floodPolynomial_sum, ih]
    rfl

/-- Permuting component lengths preserves the disjoint union up to graph isomorphism. -/
theorem cycleUnion_perm {ks ls : List ℕ} (h : ks.Perm ls) :
    Nonempty (cycleUnion ks ≃g cycleUnion ls) := by
  induction h with
  | nil => exact ⟨Iso.refl⟩
  | cons k _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨Iso.sumCongr Iso.refl e⟩
  | swap i j ks =>
    change Nonempty
      ((cycleGraph j ⊕g (cycleGraph i ⊕g cycleUnion ks)) ≃g
        (cycleGraph i ⊕g (cycleGraph j ⊕g cycleUnion ks)))
    exact ⟨Iso.sumAssoc.symm.trans
      ((Iso.sumCongr Iso.sumComm Iso.refl).trans Iso.sumAssoc)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨e₁.trans e₂⟩

private theorem neighbor_ncard_induce_closed {V : Type*} (G : SimpleGraph V)
    (S : Set V) (closed : ∀ {v w}, v ∈ S → G.Adj v w → w ∈ S) (v : S) :
    ((G.induce S).neighborSet v).ncard = (G.neighborSet v.val).ncard := by
  apply Set.ncard_congr'
  exact
    { toFun := fun w => ⟨w.val.val, w.property⟩
      invFun := fun w => ⟨⟨w.val, closed v.property w.property⟩, w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private noncomputable def sumComponentIso {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) :
    c.toSimpleGraph ⊕g G.induce (c.suppᶜ : Set V) ≃g G := by
  classical
  refine { toEquiv := Equiv.Set.sumCompl (c.supp : Set V), map_rel_iff' := ?_ }
  rintro (u | u) (v | v)
  · rfl
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : G.Adj u.val v.val := h
      exact absurd (c.mem_supp_of_adj_mem_supp u.property h') v.property
    · simp at h
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : G.Adj u.val v.val := h
      exact absurd (c.mem_supp_of_adj_mem_supp v.property h'.symm) u.property
    · simp at h
  · rfl

private theorem exists_cycleUnion_aux (N : ℕ) :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = N → (∀ v, (G.neighborSet v).ncard = 2) →
      ∃ ks : List ℕ, (∀ k ∈ ks, 3 ≤ k) ∧ Nonempty (cycleUnion ks ≃g G) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro V _ G hN hdeg
    classical
    by_cases hv : Nonempty V
    · obtain ⟨v⟩ := hv
      let c := G.connectedComponentMk v
      letI : Fintype c := Fintype.ofFinite c
      let S : Set V := c.suppᶜ
      letI : Fintype S := Fintype.ofFinite S
      have hc : ∀ w : c, (c.toSimpleGraph.neighborSet w).ncard = 2 := fun w => by
        rw [show c.toSimpleGraph = G.induce c.supp from rfl,
          neighbor_ncard_induce_closed G c.supp
            (fun ha h => c.mem_supp_of_adj_mem_supp ha h) w]
        exact hdeg _
      obtain ⟨k, hk, ⟨ec⟩⟩ := connected_two_regular_is_cycle c.toSimpleGraph
        c.connected_toSimpleGraph hc
      have hS : ∀ w : S, ((G.induce S).neighborSet w).ncard = 2 := fun w => by
        rw [neighbor_ncard_induce_closed G S (fun hu h hz =>
          hu (c.mem_supp_of_adj_mem_supp hz h.symm)) w]
        exact hdeg _
      have hlt : Fintype.card S < N := by
        rw [← hN]
        apply Fintype.card_lt_of_injective_of_notMem (b := v) Subtype.val Subtype.val_injective
        rintro ⟨w, hw⟩
        refine w.property ?_
        rw [hw]
        exact ConnectedComponent.connectedComponentMk_mem
      obtain ⟨ks, hks, ⟨er⟩⟩ := ih (Fintype.card S) hlt (G.induce S) rfl hS
      refine ⟨k :: ks, ?_, ⟨(Iso.sumCongr ec er).trans (sumComponentIso c)⟩⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hk
      · exact hks i hi
    · letI : IsEmpty V := not_nonempty_iff.mp hv
      have e : Fin 0 ≃ V := (Equiv.equivEmpty (Fin 0)).trans (Equiv.equivEmpty V).symm
      exact ⟨[], by simp, ⟨{toEquiv := e, map_rel_iff' := fun {u _} => Fin.elim0 u}⟩⟩

/-- A 2-regular finite graph is a disjoint union of cycles, indexed by their sorted lengths. -/
theorem exists_sorted_cycleUnion {V : Type} [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v, (G.neighborSet v).ncard = 2) :
    ∃ ks : List ℕ, (∀ k ∈ ks, 3 ≤ k) ∧ ks.Pairwise (· ≤ ·) ∧
      Nonempty (cycleUnion ks ≃g G) := by
  obtain ⟨ks, hks, ⟨e⟩⟩ := exists_cycleUnion_aux (Fintype.card V) G rfl hdeg
  let ls := ks.mergeSort (· ≤ ·)
  have hp : ls.Perm ks := List.mergeSort_perm _ _
  obtain ⟨ep⟩ := cycleUnion_perm hp
  exact ⟨ls, fun k hk => hks k (hp.mem_iff.mp hk), List.pairwise_mergeSort' _ _, ⟨ep.trans e⟩⟩

end FloodPolynomial
