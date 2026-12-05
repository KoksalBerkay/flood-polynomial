import FloodPolynomial.Graph
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace FloodPolynomial

open Polynomial

/-- If every vertex outside a set of forced seeds has two neighbors inside it,
the flooding seeds are exactly the supersets of that set. -/
theorem floods_iff_of_forced {V : Type*} [Fintype V] (G : SimpleGraph V)
    (forced : Finset V)
    (hlow : ∀ v ∈ forced, degree G v < 2)
    (hstep : floodStep G forced = Finset.univ)
    (seed : Finset V) : Floods G seed ↔ forced ⊆ seed := by
  constructor
  · intro h v hv
    exact mem_seed_of_floods_of_small_degree G seed (hlow v hv) h
  · intro h
    classical
    refine ⟨1, ?_⟩
    change floodStep G seed = Finset.univ
    have step_mono : floodStep G forced ⊆ floodStep G seed := by
      intro v hv
      change v ∈ forced ∪ Finset.univ.filter _ at hv
      change v ∈ seed ∪ Finset.univ.filter _
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_left _ (h hv)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have incl : forced.filter (G.Adj v) ⊆ seed.filter (G.Adj v) :=
          fun w hw => Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hw).1,
            (Finset.mem_filter.mp hw).2⟩
        exact (Finset.mem_filter.mp hv).2.trans (Finset.card_le_card incl)
    rw [hstep] at step_mono
    exact Finset.eq_univ_iff_forall.mpr (fun v => step_mono (Finset.mem_univ v))

/-- Graph equality for flooding purposes follows from equality of the seed predicates. -/
theorem floodPolynomial_eq_of_floods_iff {V : Type*} [Fintype V]
    (G H : SimpleGraph V) (h : ∀ seed, Floods G seed ↔ Floods H seed) :
    floodPolynomial G = floodPolynomial H := by
  classical
  unfold floodPolynomial
  congr 1
  ext seed
  simp [h seed]

/-- Undirected graph specified by a list of edges. Self loops are omitted. -/
def listedGraph (edges : List (Fin 12 × Fin 12)) : SimpleGraph (Fin 12) where
  Adj v w := v ≠ w ∧ ((v,w) ∈ edges ∨ (w,v) ∈ edges)
  symm := ⟨fun _ _ ⟨h, q⟩ => ⟨h.symm, q.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (edges : List (Fin 12 × Fin 12)) : DecidableRel (listedGraph edges).Adj :=
  fun v w => inferInstanceAs (Decidable (v ≠ w ∧ ((v,w) ∈ edges ∨ (w,v) ∈ edges)))

def pendantEdges : List (Fin 12 × Fin 12) :=
  [(0,4), (0,5), (1,6), (1,7), (2,8), (2,9), (3,10), (3,11)]

def cores : Fin 4 → List (Fin 12 × Fin 12) :=
  ![[(0,1),(1,2),(2,3)], [(0,1),(0,2),(0,3)], [(0,1),(1,2),(2,3),(0,3)],
    [(0,1),(1,2),(0,2),(2,3)]]

def exampleGraph (i : Fin 4) : SimpleGraph (Fin 12) := listedGraph (cores i ++ pendantEdges)

instance (i : Fin 4) : DecidableRel (exampleGraph i).Adj :=
  inferInstanceAs (DecidableRel (listedGraph (cores i ++ pendantEdges)).Adj)

def forcedLeaves : Finset (Fin 12) := Finset.univ.filter (fun v => 4 ≤ v.val)

def neighborCount (i : Fin 4) (seed : Finset (Fin 12)) (v : Fin 12) : ℕ :=
  (seed.filter ((exampleGraph i).Adj v)).card

private theorem leaf_certificate :
    ∀ (i : Fin 4) (v : Fin 12), v ∈ forcedLeaves →
      neighborCount i Finset.univ v < 2 := by decide

private theorem core_certificate :
    ∀ (i : Fin 4) (v : Fin 12), v ∉ forcedLeaves →
      2 ≤ neighborCount i forcedLeaves v := by decide

private theorem degree_example (i : Fin 4) (v : Fin 12) :
    degree (exampleGraph i) v = neighborCount i Finset.univ v :=
  congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

set_option maxHeartbeats 1000000 in
theorem exampleGraph_floods_iff (i : Fin 4) (seed : Finset (Fin 12)) :
    Floods (exampleGraph i) seed ↔ forcedLeaves ⊆ seed := by
  apply floods_iff_of_forced
  · intro v hv
    rw [degree_example]
    exact leaf_certificate i v hv
  · apply Finset.eq_univ_iff_forall.mpr
    intro v
    simp only [floodStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : v ∈ forcedLeaves
    · exact Or.inl hv
    · apply Or.inr
      have he := congrArg Finset.card
        (Finset.filter_congr_decidable forcedLeaves ((exampleGraph i).Adj v)
          (fun _ => Classical.propDecidable _))
      rw [he]
      exact core_certificate i v hv

theorem exampleGraph_equal_floodPolynomial (i j : Fin 4) :
    floodPolynomial (exampleGraph i) = floodPolynomial (exampleGraph j) :=
  floodPolynomial_eq_of_floods_iff _ _ (fun seed =>
    (exampleGraph_floods_iff i seed).trans (exampleGraph_floods_iff j seed).symm)

/-- Count induced triples having exactly the specified number of edges. -/
def inducedTripleCount (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 12)).powersetCard 3 |>.filter fun t =>
    ((t.product t).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card = k).card

def tripleCounts (i : Fin 4) : Fin 4 → ℕ := fun k => inducedTripleCount (exampleGraph i) k.val

def expectedCounts : Fin 4 → Fin 4 → ℕ :=
  ![![128,74,18,0], ![129,72,19,0], ![124,72,24,0], ![124,73,22,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem tripleCounts_eq (i : Fin 4) (k : Fin 4) :
    tripleCounts i k = expectedCounts i k := by
  revert i k
  decide

/-- The four witnesses distinguish every real-valued linear statistic of triples
except for a multiple of the total number of triples. -/
theorem tripleWeights_constant (w₀ w₁ w₂ w₃ : ℝ)
    (h : ∀ i j : Fin 4,
      w₀ * tripleCounts i 0 + w₁ * tripleCounts i 1 +
        w₂ * tripleCounts i 2 + w₃ * tripleCounts i 3 =
      w₀ * tripleCounts j 0 + w₁ * tripleCounts j 1 +
        w₂ * tripleCounts j 2 + w₃ * tripleCounts j 3) :
    w₀ = w₁ ∧ w₁ = w₂ ∧ w₂ = w₃ := by
  have h₁ := h 1 0
  have h₂ := h 2 0
  have h₃ := h 3 0
  simp only [tripleCounts_eq] at h₁ h₂ h₃
  change w₀ * (129 : ℕ) + w₁ * (72 : ℕ) + w₂ * (19 : ℕ) + w₃ * (0 : ℕ) =
    w₀ * (128 : ℕ) + w₁ * (74 : ℕ) + w₂ * (18 : ℕ) + w₃ * (0 : ℕ) at h₁
  change w₀ * (124 : ℕ) + w₁ * (72 : ℕ) + w₂ * (24 : ℕ) + w₃ * (0 : ℕ) =
    w₀ * (128 : ℕ) + w₁ * (74 : ℕ) + w₂ * (18 : ℕ) + w₃ * (0 : ℕ) at h₂
  change w₀ * (124 : ℕ) + w₁ * (73 : ℕ) + w₂ * (22 : ℕ) + w₃ * (1 : ℕ) =
    w₀ * (128 : ℕ) + w₁ * (74 : ℕ) + w₂ * (18 : ℕ) + w₃ * (0 : ℕ) at h₃
  norm_num at h₁ h₂ h₃
  constructor
  · linarith
  constructor <;> linarith

private def coreParents : Fin 4 → Fin 4 → Fin 12 :=
  ![![0,0,1,2], ![0,0,0,0], ![0,0,1,0], ![0,0,0,2]]

private def exampleParent (i : Fin 4) (v : Fin 12) : Fin 12 :=
  if h : v.val < 4 then coreParents i ⟨v.val, h⟩
  else ⟨(v.val - 4) / 2, by omega⟩

private theorem exampleParent_lt :
    ∀ (i : Fin 4) (v : Fin 12), v ≠ 0 → (exampleParent i v).val < v.val := by decide

private theorem exampleParent_adj :
    ∀ (i : Fin 4) (v : Fin 12), v ≠ 0 → (exampleGraph i).Adj (exampleParent i v) v := by decide

private theorem zero_reachable_example (i : Fin 4) (v : Fin 12) :
    (exampleGraph i).Reachable 0 v := by
  by_cases hv : v = 0
  · subst v
    exact SimpleGraph.Reachable.refl _
  · exact (zero_reachable_example i (exampleParent i v)).trans
      (exampleParent_adj i v hv).reachable
termination_by v.val
decreasing_by exact exampleParent_lt i v hv

theorem exampleGraph_connected (i : Fin 4) : (exampleGraph i).Connected :=
  ⟨fun u v => (zero_reachable_example i u).symm.trans (zero_reachable_example i v)⟩

/-- A linear combination of induced triple counts determined by the flood
polynomial on connected graphs must have four equal weights. -/
theorem weights_of_invariant_triple_statistic (w₀ w₁ w₂ w₃ : ℝ)
    (invariant : ∀ (G H : SimpleGraph (Fin 12)) [DecidableRel G.Adj] [DecidableRel H.Adj],
      G.Connected → H.Connected → floodPolynomial G = floodPolynomial H →
      w₀ * inducedTripleCount G 0 + w₁ * inducedTripleCount G 1 +
        w₂ * inducedTripleCount G 2 + w₃ * inducedTripleCount G 3 =
      w₀ * inducedTripleCount H 0 + w₁ * inducedTripleCount H 1 +
        w₂ * inducedTripleCount H 2 + w₃ * inducedTripleCount H 3) :
    w₀ = w₁ ∧ w₁ = w₂ ∧ w₂ = w₃ :=
  tripleWeights_constant w₀ w₁ w₂ w₃ (fun i j =>
    @invariant (exampleGraph i) (exampleGraph j) _ _
      (exampleGraph_connected i) (exampleGraph_connected j)
      (exampleGraph_equal_floodPolynomial i j))

end FloodPolynomial
