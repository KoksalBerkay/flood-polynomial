import FloodPolynomial.CycleUnion
import FloodPolynomial.PathCycleAlgebra
import FloodPolynomial.PathFactorRegular
import FloodPolynomial.SmallIndex

namespace FloodPolynomial

open Polynomial SimpleGraph

/-! ### Elementary facts about the doubling lists -/

private theorem doublingLengths_ge {r m : ℕ} (hm : 3 ≤ m) :
    ∀ k ∈ doublingLengths m r, 3 ≤ k := by
  induction r generalizing m with
  | zero => simp [doublingLengths]
  | succ r ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hm
    · exact ih (by omega) k hk

private theorem doublingLengths_sum (r m : ℕ) :
    (doublingLengths m r).sum + m = m * 2 ^ r := by
  induction r generalizing m with
  | zero => simp [doublingLengths]
  | succ r ih =>
    have h := ih (2 * m)
    rw [doublingLengths, List.sum_cons, pow_succ]
    linarith

/-! ### Polynomials of the cycle unions -/

/-- The local polynomial of a graph isomorphic to a cycle union is the product of the
source cycle polynomials. -/
private theorem local_poly_of_iso {ks : List ℕ} {d : ℕ} {H : SimpleGraph (Fin d)}
    (e : cycleUnion ks ≃g H) :
    FloodPolynomial.floodPolynomial H =
      (ks.map fun k => Papers.arxiv_2504_04233.floodPolynomial (cycleGraph k)).prod := by
  rw [floodPolynomial_eq_source, ← Papers.arxiv_2504_04233.iso_floodPolynomial_eq e,
    cycleUnion_sourcePolynomial]

/-- A graph isomorphic to a cycle union has the path factorization iff the polynomial identity
holds after the substitution. -/
private theorem factor_iff_of_iso {m n d : ℕ} (hm : 0 < m) (hn : 0 < n) {ks : List ℕ}
    (hks : ∀ k ∈ ks, 3 ≤ k) (hsum : n = m + ks.sum) {H : SimpleGraph (Fin d)}
    (e : cycleUnion ks ≃g H) :
    FloodPolynomial.floodPolynomial (pathGraph n) =
        FloodPolynomial.floodPolynomial (pathGraph m) * FloodPolynomial.floodPolynomial H ↔
      (1 - X ^ m) * cycleFactors ks = (1 - X ^ n : ℤ[X]) := by
  rw [← path_cycle_equation_iff hm hn ks hks hsum, local_poly_of_iso e]
  simp only [floodPolynomial_eq_source]
  rfl

/-- The vertex count of a graph isomorphic to a cycle union is the sum of the lengths. -/
private theorem card_of_iso {ks : List ℕ} {d : ℕ} {H : SimpleGraph (Fin d)}
    (e : cycleUnion ks ≃g H) : d = ks.sum := by
  have := Fintype.card_congr e.toEquiv
  simpa using this.symm

/-! ### Structure theorem -/

/-- **Structure.** Every factor graph `H` on `Fin d` for the factorization `P_n = P_m * H` is,
up to isomorphism, the empty graph (`n = m`), the singleton (`m = 1`, `n = 2`), or the
disjoint union of cycles of lengths `m, 2m, 4m, …` (`3 ≤ m`, `n = m * 2^r`, `r > 0`). -/
theorem pathFactor_structure {m n d : ℕ} (hm : 0 < m) (hn : 0 < n)
    (H : SimpleGraph (Fin d))
    (h : FloodPolynomial.floodPolynomial (SimpleGraph.pathGraph n) =
      FloodPolynomial.floodPolynomial (SimpleGraph.pathGraph m) *
        FloodPolynomial.floodPolynomial H) :
    (n = m ∧ d = 0) ∨ (m = 1 ∧ n = 2 ∧ d = 1) ∨
      (3 ≤ m ∧ ∃ r : ℕ, 0 < r ∧ n = m * 2 ^ r ∧
        Nonempty (cycleUnion (doublingLengths m r) ≃g H)) := by
  have hnd := order_of_path_factor H h
  by_cases hd : d ≤ 1
  · rcases path_factor_of_order_le_one hm hd H h with h' | h'
    · left; omega
    · right; left; omega
  · push Not at hd
    by_cases hm3 : 3 ≤ m
    · have hreg := two_regular_of_path_factor hm3 (by omega) H h
      obtain ⟨ks, hks3, hsort, ⟨e⟩⟩ := exists_sorted_cycleUnion H hreg
      have hsum : n = m + ks.sum := by rw [← card_of_iso e]; exact hnd
      have heq := (factor_iff_of_iso hm hn hks3 hsum e).mp h
      obtain ⟨r, hr, hkr⟩ := cycleFactors_classify ks m n hm hn
        (fun k hk => by have := hks3 k hk; omega) hsort heq
      subst hkr
      refine Or.inr (Or.inr ⟨hm3, r, ?_, hr, ⟨e⟩⟩)
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · simp at hr; omega
      · exact hr0
    · exfalso
      have hm' : m = 1 ∨ m = 2 := by omega
      exact not_hasPathFactor_small hm' (by omega) ⟨d, H, h⟩

/-! ### Sufficiency -/

/-- **Sufficiency.** The three normal forms do give a factorization of `P_n`. -/
theorem pathFactor_of_normal_form {m n d : ℕ} (hm : 0 < m) (hn : 0 < n)
    (H : SimpleGraph (Fin d))
    (h : (n = m ∧ d = 0) ∨ (m = 1 ∧ n = 2 ∧ d = 1) ∨
      (3 ≤ m ∧ ∃ r : ℕ, 0 < r ∧ n = m * 2 ^ r ∧
        Nonempty (cycleUnion (doublingLengths m r) ≃g H))) :
    FloodPolynomial.floodPolynomial (SimpleGraph.pathGraph n) =
      FloodPolynomial.floodPolynomial (SimpleGraph.pathGraph m) *
        FloodPolynomial.floodPolynomial H := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hm3, r, -, rfl, ⟨e⟩⟩
  · haveI : IsEmpty (Fin 0) := inferInstance
    rw [floodPolynomial_eq_source H, Papers.arxiv_2504_04233.floodPolynomial_of_isEmpty, mul_one]
  · rw [floodPolynomial_eq_source, floodPolynomial_eq_source, floodPolynomial_eq_source,
      Papers.arxiv_2504_04233.floodPolynomial_pathGraph_one,
      Papers.arxiv_2504_04233.floodPolynomial_pathGraph_two,
      Papers.arxiv_2504_04233.floodPolynomial_of_unique]
    ring
  · have hsum : m * 2 ^ r = m + (doublingLengths m r).sum := by
      have := doublingLengths_sum r m
      omega
    have hpos : 0 < m * 2 ^ r := Nat.mul_pos hm (by positivity)
    exact (factor_iff_of_iso hm hpos (doublingLengths_ge hm3) hsum e).mpr
      (cycleFactors_doubling m r)

/-- **Exact graph characterization of Question 6.2.** For positive `m`, `n` and every finite
simple graph `H` on `Fin d`, the factorization `P_n = P_m * H` holds iff `H` is, up to
isomorphism, the empty graph (`n = m`), the singleton (`m = 1`, `n = 2`), or the disjoint union
of cycles of sizes `m, 2m, …, 2^(r-1) m` (`3 ≤ m`, `n = m * 2^r`, `r > 0`). -/
theorem pathFactor_graph_characterization {m n d : ℕ} (hm : 0 < m) (hn : 0 < n)
    (H : SimpleGraph (Fin d)) :
    FloodPolynomial.floodPolynomial (SimpleGraph.pathGraph n) =
        FloodPolynomial.floodPolynomial (SimpleGraph.pathGraph m) *
          FloodPolynomial.floodPolynomial H ↔
      (n = m ∧ d = 0) ∨ (m = 1 ∧ n = 2 ∧ d = 1) ∨
        (3 ≤ m ∧ ∃ r : ℕ, 0 < r ∧ n = m * 2 ^ r ∧
          Nonempty (cycleUnion (doublingLengths m r) ≃g H)) :=
  ⟨pathFactor_structure hm hn H, pathFactor_of_normal_form hm hn H⟩

/-! ### The existence classification -/

/-- **Question 6.2.** Classification of the pairs `(m, n)` for which `P_m` divides `P_n`
with a graph cofactor. -/
theorem pathFactor_classification : PathFactorClassification := by
  intro m n hm hn
  constructor
  · rintro ⟨d, H, h⟩
    rcases pathFactor_structure hm hn H h with ⟨h1, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, r, hr, h2, -⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, r, hr, h2⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨hm3, r, hr, rfl⟩)
    · exact ⟨0, ⊥, pathFactor_of_normal_form hm hn _ (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨1, ⊥, pathFactor_of_normal_form hm hn _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
    · let ks := doublingLengths m r
      let e : Fin ks.sum ≃ CycleVertices ks :=
        (Fintype.equivFinOfCardEq (card_cycleVertices ks)).symm
      let H : SimpleGraph (Fin ks.sum) := (cycleUnion ks).comap e
      have eH : cycleUnion ks ≃g H := (Iso.comap e (cycleUnion ks)).symm
      exact ⟨ks.sum, H, pathFactor_of_normal_form hm hn H
        (Or.inr (Or.inr ⟨hm3, r, hr, rfl, ⟨eH⟩⟩))⟩

end FloodPolynomial
