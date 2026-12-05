import FloodPolynomial.SourceBridge
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace FloodPolynomial

open SimpleGraph Papers.arxiv_2504_04233

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Keep just the edges whose endpoints both have degree two in the original graph. -/
def triggerGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (G.neighborSet u).ncard = 2 ∧ (G.neighborSet v).ncard = 2
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

omit [Fintype V] in
private theorem triggerGraph_le : triggerGraph G ≤ G := fun _ _ h => h.1

/-- Each trigger corresponds to an edge of the restricted graph. -/
theorem card_triggersFinset_eq_card_edgeFinset :
    (triggersFinset G).card = (by classical exact (triggerGraph G).edgeFinset.card) := by
  classical
  symm
  apply Finset.card_bij (fun s _ => s.toFinset)
  · intro s
    induction s using Sym2.inductionOn with
    | _ u v =>
      intro h
      have hadj : (triggerGraph G).Adj u v := by
        simpa only [mem_edgeFinset, mem_edgeSet] using h
      rw [Sym2.toFinset_mk_eq, mem_triggersFinset, isTrigger_pair_iff]
      exact ⟨G.ne_of_adj hadj.1, hadj.1, hadj.2⟩
  · intro s _ t _ h
    exact Sym2.ext (fun v => by simpa using (Finset.ext_iff.mp h v))
  · intro s hs
    obtain ⟨u, v, _, rfl, h, hu, hv⟩ := isTrigger_iff.mp (mem_triggersFinset.mp hs)
    exact ⟨s(u,v), by simpa only [mem_edgeFinset, mem_edgeSet] using
      (show (triggerGraph G).Adj u v from ⟨h, hu, hv⟩), Sym2.toFinset_mk_eq⟩

private theorem triggerGraph_degree_le_two (v : V) :
    (by classical exact (triggerGraph G).degree v) ≤ 2 := by
  classical
  by_cases h : (G.neighborSet v).ncard = 2
  · exact ((triggerGraph G).degree_le_of_le (triggerGraph_le G)).trans
      (by rw [← ncard_neighborSet, h])
  · have hempty : (triggerGraph G).neighborFinset v = ∅ := by
      ext w
      simp [triggerGraph, h]
    simp [SimpleGraph.degree, hempty]

/-- A graph with as many triggers as vertices has degree two at every vertex. -/
theorem two_regular_of_trigger_count (h : (triggersFinset G).card = Fintype.card V) :
    ∀ v, (G.neighborSet v).ncard = 2 := by
  classical
  rw [card_triggersFinset_eq_card_edgeFinset] at h
  have hsum := (triggerGraph G).sum_degrees_eq_twice_card_edges
  rw [h] at hsum
  intro v
  by_contra hv
  have hzero : (triggerGraph G).degree v = 0 := by
    have hempty : (triggerGraph G).neighborFinset v = ∅ := by
      ext w
      simp [triggerGraph, hv]
    simp [SimpleGraph.degree, hempty]
  have hlt := Finset.sum_lt_sum
    (fun w (_ : w ∈ Finset.univ) => triggerGraph_degree_le_two G w)
    ⟨v, Finset.mem_univ v, show (triggerGraph G).degree v < 2 by omega⟩
  rw [hsum] at hlt
  simp [Nat.mul_comm] at hlt

end FloodPolynomial
