import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace FloodPolynomial

open SimpleGraph

private theorem cycle_neighbors_ncard {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((cycleGraph n).neighborSet i).ncard = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [Set.ncard_eq_toFinset_card']
  exact cycleGraph_degree_three_le

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The cyclic order of a spanning cycle in a 2-regular graph is an isomorphism. -/
theorem iso_cycleGraph_of_spanning_cycle
    (hdeg : ∀ v, (G.neighborSet v).ncard = 2)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle)
    (hspan : p.toSubgraph.verts = Set.univ) : Nonempty (cycleGraph p.length ≃g G) := by
  classical
  have len := hp.three_le_length
  have lenpos : 0 < p.length := by omega
  haveI : NeZero p.length := ⟨by omega⟩
  let f : Fin p.length → V := fun i => p.getVert i.val
  have inj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (hp.getVert_injOn' (by have := i.isLt; simp only [Set.mem_setOf_eq]; omega)
      (by have := j.isLt; simp only [Set.mem_setOf_eq]; omega) hij)
  have surj : Function.Surjective f := by
    intro w
    have hw : w ∈ p.toSubgraph.verts := hspan ▸ Set.mem_univ w
    rw [Walk.mem_verts_toSubgraph, Walk.mem_support_iff_exists_getVert] at hw
    obtain ⟨i, hi, hle⟩ := hw
    by_cases hlt : i < p.length
    · exact ⟨⟨i,hlt⟩, hi⟩
    · have he : i = p.length := by omega
      subst i
      exact ⟨⟨0,lenpos⟩, by simpa [f] using hi⟩
  let e := Equiv.ofBijective f ⟨inj, surj⟩
  have succAdj (i : Fin p.length) : G.Adj (f i) (f (i + 1)) := by
    have hnext := p.adj_getVert_succ i.isLt
    have hval : (i + 1 : Fin p.length).val = (i.val + 1) % p.length := by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < p.length)]
    by_cases hlt : i.val + 1 < p.length
    · simpa only [f, hval, Nat.mod_eq_of_lt hlt] using hnext
    · have he : i.val + 1 = p.length := by have := i.isLt; omega
      simpa [f, hval, he] using hnext
  have fadj {i j : Fin p.length} (h : (cycleGraph p.length).Adj i j) :
      G.Adj (f i) (f j) := by
    have hon : (i - j).val = 1 ∨ (j - i).val = 1 :=
      cycleGraph_adj'.mp h
    have hOne : (1 : Fin p.length).val = 1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < p.length)]
    rcases hon with h | h
    · have hij : i = j + 1 := by
        have he : i - j = 1 := Fin.ext (h.trans hOne.symm)
        simpa [add_comm] using (sub_eq_iff_eq_add.mp he)
      exact hij ▸ (succAdj j).symm
    · have hij : j = i + 1 := by
        have he : j - i = 1 := Fin.ext (h.trans hOne.symm)
        simpa [add_comm] using (sub_eq_iff_eq_add.mp he)
      exact hij ▸ succAdj i
  have neigh (i : Fin p.length) :
      f '' (cycleGraph p.length).neighborSet i = G.neighborSet (f i) := by
    apply Set.eq_of_subset_of_ncard_le
    · rintro w ⟨j, hj, rfl⟩
      exact fadj hj
    · rw [Set.ncard_image_of_injective _ inj, hdeg]
      exact (cycle_neighbors_ncard len i).ge
    · exact Set.toFinite _
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro i j
  change G.Adj (f i) (f j) ↔ (cycleGraph p.length).Adj i j
  refine ⟨fun h => ?_, fadj⟩
  have hf : f j ∈ G.neighborSet (f i) := h
  rw [← neigh i] at hf
  obtain ⟨k, hk, hkj⟩ := hf
  exact (inj hkj) ▸ hk

/-- A finite connected graph of degree two at every vertex is a simple cycle. -/
theorem connected_two_regular_is_cycle (hc : G.Connected)
    (hdeg : ∀ v, (G.neighborSet v).ncard = 2) :
    ∃ k ≥ 3, Nonempty (cycleGraph k ≃g G) := by
  obtain ⟨v⟩ := hc.nonempty
  have hcyc : G.IsCycles := fun {v} _ => hdeg v
  have hn : (G.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hdeg]; decide)
  let c := G.connectedComponentMk v
  obtain ⟨p, hp, hsupp⟩ :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := c) ConnectedComponent.connectedComponentMk_mem hn
  have hall : c.supp = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro w
    exact ConnectedComponent.sound (hc w v)
  exact ⟨p.length, hp.three_le_length, iso_cycleGraph_of_spanning_cycle G hdeg p hp
    (hsupp.trans hall)⟩

end FloodPolynomial
