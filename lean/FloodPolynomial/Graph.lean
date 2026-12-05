import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Sum

namespace FloodPolynomial

open Polynomial

variable {V : Type*} [Fintype V]

/-- One synchronous round of threshold-two flooding. -/
noncomputable def floodStep (G : SimpleGraph V) (wet : Finset V) : Finset V := by
  classical
  exact wet ∪ Finset.univ.filter (fun v => 2 ≤ (wet.filter (G.Adj v)).card)

/-- The given seed set eventually floods every vertex. -/
def Floods (G : SimpleGraph V) (seed : Finset V) : Prop :=
  ∃ rounds : ℕ, (floodStep G)^[rounds] seed = Finset.univ

/-- A flooding seed set contributes one monomial weighted by its size. -/
noncomputable def floodPolynomial (G : SimpleGraph V) : ℤ[X] := by
  classical
  exact ∑ seed ∈ (Finset.univ : Finset V).powerset.filter (Floods G), X ^ seed.card

/-- Question 6.2 asks for the pairs of positive path sizes satisfying this predicate. -/
def HasPathFactor (m n : ℕ) : Prop :=
  ∃ (d : ℕ) (H : SimpleGraph (Fin d)),
    floodPolynomial (SimpleGraph.pathGraph n) =
      floodPolynomial (SimpleGraph.pathGraph m) * floodPolynomial H

/-- The complete existence classification, including the small path cases. -/
def PathFactorClassification : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    (HasPathFactor m n ↔
      n = m ∨ (m = 1 ∧ n = 2) ∨
        (3 ≤ m ∧ ∃ r : ℕ, 0 < r ∧ n = m * 2 ^ r))

lemma subset_floodStep (G : SimpleGraph V) (wet : Finset V) : wet ⊆ floodStep G wet := by
  classical
  exact Finset.subset_union_left

/-- The full seed set floods in zero rounds. -/
theorem floods_univ (G : SimpleGraph V) : Floods G Finset.univ := ⟨0, rfl⟩

/-- The number of neighbors of a vertex. -/
noncomputable def degree (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (G.Adj v)).card

/-- A dry vertex with fewer than two neighbors cannot enter a flood. -/
theorem mem_seed_of_floods_of_small_degree (G : SimpleGraph V) (seed : Finset V)
    {v : V} (hdegree : degree G v < 2)
    (h : Floods G seed) : v ∈ seed := by
  classical
  unfold degree at hdegree
  have stay_dry (s : Finset V) (hv : v ∉ s) : v ∉ floodStep G s := by
    intro hm
    rcases Finset.mem_union.mp hm with hs | hs
    · exact hv hs
    · have hn := (Finset.mem_filter.mp hs).2
      have hsub : s.filter (G.Adj v) ⊆ Finset.univ.filter (G.Adj v) :=
        fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩
      have hcard := Finset.card_le_card hsub
      omega
  by_contra hv
  obtain ⟨rounds, hrounds⟩ := h
  have dry (r : ℕ) : v ∉ (floodStep G)^[r] seed := by
    induction r with
    | zero => exact hv
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact stay_dry _ ih
  exact dry rounds (hrounds ▸ Finset.mem_univ v)

/-- The unique largest seed set contributes the top coefficient. -/
theorem floodPolynomial_coeff_card (G : SimpleGraph V) :
    (floodPolynomial G).coeff (Fintype.card V) = 1 := by
  classical
  unfold floodPolynomial
  rw [finsetSum_coeff, Finset.sum_eq_single Finset.univ]
  · simp
  · intro s hs hne
    have hlt : s.card < (Finset.univ : Finset V).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩)
    rw [coeff_X_pow, if_neg]
    simpa using (ne_of_gt hlt)
  · intro h
    exact False.elim (h (by simp [floods_univ]))

/-- The degree of the flood polynomial is the order of the graph. -/
theorem floodPolynomial_natDegree (G : SimpleGraph V) :
    (floodPolynomial G).natDegree = Fintype.card V := by
  classical
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    unfold floodPolynomial
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro s _
    have hcard : s.card ≤ Fintype.card V := Finset.card_le_univ s
    rw [coeff_X_pow, if_neg (by omega)]
  · exact le_natDegree_of_ne_zero (by rw [floodPolynomial_coeff_card]; decide)

/-- Every realizing graph has exactly the difference of the two path orders. -/
theorem order_of_path_factor {m n d : ℕ} (H : SimpleGraph (Fin d))
    (h : floodPolynomial (SimpleGraph.pathGraph n) =
      floodPolynomial (SimpleGraph.pathGraph m) * floodPolynomial H) : n = m + d := by
  have nonzero {W : Type} [Fintype W] (G : SimpleGraph W) : floodPolynomial G ≠ 0 := by
    intro he
    have hc := floodPolynomial_coeff_card G
    simp [he] at hc
  have hdegree := congrArg Polynomial.natDegree h
  rw [natDegree_mul (nonzero _) (nonzero _)] at hdegree
  simpa only [floodPolynomial_natDegree, Fintype.card_fin] using hdegree

end FloodPolynomial
