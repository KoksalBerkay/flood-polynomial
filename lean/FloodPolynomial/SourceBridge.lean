import FloodPolynomial.Graph
import FloodPolynomial.Source.DryCounts
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Ring

namespace FloodPolynomial

open Polynomial
open Papers.arxiv_2504_04233
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem iterate_eq_source (seed : Finset V) (k : ℕ) :
    (floodStep G)^[k] seed = (by classical exact cascadeFinsetSeq G seed k) := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

/-- The two definitions of flooding agree, round for round. -/
theorem floods_iff_source (seed : Finset V) :
    Floods G seed ↔ IsFloodingCascadeSet G (seed : Set V) := by
  classical
  constructor
  · rintro ⟨k, hk⟩
    apply isFloodingCascadeSet_iff.mpr
    have he : cascadeSeq G (seed : Set V) k = Set.univ := by
      rw [← coe_cascadeFinsetSeq, ← iterate_eq_source G, hk]
      exact Finset.coe_univ
    exact Set.eq_univ_of_univ_subset (he ▸ cascadeSeq_subset_cascadeClosure G _ _)
  · intro hf
    refine ⟨Fintype.card V, ?_⟩
    rw [iterate_eq_source G]
    exact (isFloodingCascadeSet_coe_iff_cascadeFinsetSeq G seed).mp hf

/-- The proof's local polynomial agrees with the ported polynomial. -/
theorem floodPolynomial_eq_source :
    FloodPolynomial.floodPolynomial G = Papers.arxiv_2504_04233.floodPolynomial G := by
  classical
  rw [Papers.arxiv_2504_04233.floodPolynomial_def]
  unfold FloodPolynomial.floodPolynomial
  congr 1
  ext seed
  simp [floods_iff_source G seed]

/-- Number of vertices with at least two neighbors, as an integer. -/
noncomputable def eligible (G : SimpleGraph V) : ℤ :=
  (Fintype.card V : ℤ) - ((isolatedOrLeafFinset G).card : ℤ)

/-- Number of edges joining two vertices of degree exactly two. -/
noncomputable def triggers (G : SimpleGraph V) : ℤ := ((triggersFinset G).card : ℤ)

/-- The first nonconstant coefficient of the reversed flood polynomial. -/
theorem reverse_coeff_one [Nonempty V] :
    (FloodPolynomial.floodPolynomial G).reverse.coeff 1 = eligible G := by
  rw [floodPolynomial_eq_source, coeff_reverse, natDegree_floodPolynomial,
    revAt_le (Fintype.card_pos (α := V))]
  unfold eligible
  linarith [card_isolatedOrLeafFinset_eq_sub_coeff_floodPolynomial G]

/-- The constant coefficient of the reversed flood polynomial is one. -/
theorem reverse_coeff_zero :
    (FloodPolynomial.floodPolynomial G).reverse.coeff 0 = 1 := by
  rw [coeff_reverse, revAt_le (Nat.zero_le _), Nat.sub_zero, floodPolynomial_natDegree]
  exact floodPolynomial_coeff_card G


private theorem twice_choose_two (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

/-- The quadratic coefficient counts pairs of eligible vertices after removing triggers. -/
theorem twice_reverse_coeff_two (hcard : 2 ≤ Fintype.card V) :
    2 * (FloodPolynomial.floodPolynomial G).reverse.coeff 2 =
      eligible G * (eligible G - 1) - 2 * triggers G := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let N := Fintype.card V
  let L := (isolatedOrLeafFinset G).card
  have hL : L ≤ N := Finset.card_le_univ _
  have hT := card_triggersFinset_eq G hcard
  have hfirst := card_isolatedOrLeafFinset_eq_sub_coeff_floodPolynomial G
  rw [← card_isolatedOrLeafFinset_eq_sub_floodCount G] at hT
  rw [floodPolynomial_eq_source, coeff_reverse, natDegree_floodPolynomial, revAt_le hcard]
  change 2 * (Papers.arxiv_2504_04233.floodPolynomial G).coeff (N - 2) =
    ((N : ℤ) - L) * ((N : ℤ) - L - 1) - 2 * (triggersFinset G).card
  have hL' := twice_choose_two L
  have hN := twice_choose_two N
  have hNL := twice_choose_two (N - L)
  rw [Int.ofNat_sub hL] at hNL
  change (L : ℤ) = (N : ℤ) -
    (Papers.arxiv_2504_04233.floodPolynomial G).coeff (N - 1) at hfirst
  change ((triggersFinset G).card : ℤ) = (N.choose 2 : ℤ) -
    ((N : ℤ) - 1) * ((N : ℤ) -
    (Papers.arxiv_2504_04233.floodPolynomial G).coeff (N - 1)) +
    (L.choose 2 : ℤ) - (Papers.arxiv_2504_04233.floodPolynomial G).coeff (N - 2) at hT
  nlinarith [hfirst, hL', hN, hNL, hT]

private theorem coeff_product_one (p q : ℤ[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  simp [coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_range_succ]

private theorem coeff_product_two (p q : ℤ[X]) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 +
      p.coeff 2 * q.coeff 0 := by
  simp [coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_range_succ, add_assoc]

/-- A product of flood polynomials adds both the eligible-vertex counts and the trigger counts. -/
theorem counts_of_floodPolynomial_product {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] (GA : SimpleGraph A) (GB : SimpleGraph B)
    (GC : SimpleGraph C) (ha : 2 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B)
    (hc : 2 ≤ Fintype.card C)
    (h : FloodPolynomial.floodPolynomial GC =
      FloodPolynomial.floodPolynomial GA * FloodPolynomial.floodPolynomial GB) :
    eligible GC = eligible GA + eligible GB ∧
      triggers GC = triggers GA + triggers GB := by
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hr := congrArg Polynomial.reverse h
  rw [reverse_mul_of_domain] at hr
  have h1 := congrArg (fun p : ℤ[X] => p.coeff 1) hr
  have h2 := congrArg (fun p : ℤ[X] => p.coeff 2) hr
  simp only [coeff_product_one, reverse_coeff_zero, reverse_coeff_one, one_mul, mul_one] at h1
  simp only [coeff_product_two, reverse_coeff_zero, reverse_coeff_one, one_mul, mul_one] at h2
  refine ⟨by linarith, ?_⟩
  nlinarith [twice_reverse_coeff_two GA ha, twice_reverse_coeff_two GB hb,
    twice_reverse_coeff_two GC hc,
    congrArg (fun a : ℤ => a * (a - 1)) h1]

end FloodPolynomial
