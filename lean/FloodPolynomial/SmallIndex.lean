import FloodPolynomial.PathCoefficients
import FloodPolynomial.TriggerObstruction
import Mathlib.Tactic.LinearCombination

namespace FloodPolynomial

open Polynomial SimpleGraph Papers.arxiv_2504_04233

private theorem path_poly_small {m : ℕ} (hm : m = 1 ∨ m = 2) :
    FloodPolynomial.floodPolynomial (pathGraph m) = X ^ m := by
  rcases hm with rfl | rfl
  · rw [floodPolynomial_eq_source, floodPolynomial_pathGraph_one, pow_one]
  · rw [floodPolynomial_eq_source, floodPolynomial_pathGraph_two]

/-- A flood polynomial of a path with at least three vertices is never `P_{m} * X`
when `m ≥ 2`; the extra summand `X * P_{m-1}` of the recurrence is nonzero. -/
theorem floodPolynomial_pathGraph_succ_ne_mul_X {m : ℕ} (hm : 2 ≤ m) :
    FloodPolynomial.floodPolynomial (pathGraph (m + 1)) ≠
      FloodPolynomial.floodPolynomial (pathGraph m) * X := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  intro h
  rw [floodPolynomial_eq_source, floodPolynomial_eq_source,
    floodPolynomial_pathGraph_add_two (n := j) (by omega)] at h
  have h0 : X * Papers.arxiv_2504_04233.floodPolynomial (pathGraph j) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h0 with hx | hp
  · exact X_ne_zero hx
  · exact (monic_floodPolynomial (pathGraph j)).ne_zero hp

/-- If the cofactor has at most one vertex, then only the trivial case `n = m` and the
exceptional case `(m, n) = (1, 2)` occur. -/
theorem path_factor_of_order_le_one {m n d : ℕ} (hm : 0 < m) (hd : d ≤ 1)
    (H : SimpleGraph (Fin d))
    (h : FloodPolynomial.floodPolynomial (pathGraph n) =
      FloodPolynomial.floodPolynomial (pathGraph m) * FloodPolynomial.floodPolynomial H) :
    n = m ∨ (m = 1 ∧ n = 2) := by
  have hn := order_of_path_factor H h
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · left; omega
  · have hX : FloodPolynomial.floodPolynomial H = X := by
      rw [floodPolynomial_eq_source, floodPolynomial_of_unique]
    rw [hX] at h
    have hn' : n = m + 1 := by omega
    subst hn'
    by_cases hm2 : 2 ≤ m
    · exact (floodPolynomial_pathGraph_succ_ne_mul_X hm2 h).elim
    · right; omega

/-- For `m = 1, 2` and `n ≥ 3` there is no cofactor. -/
theorem not_hasPathFactor_small {m n : ℕ} (hm : m = 1 ∨ m = 2) (hn : 3 ≤ n) :
    ¬ HasPathFactor m n := by
  rintro ⟨d, H, h⟩
  have hnd := order_of_path_factor H h
  by_cases hd2 : 2 ≤ d
  · rw [path_poly_small hm] at h
    have hr := congrArg Polynomial.reverse h
    rw [reverse_X_pow_mul] at hr
    haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have h1 : (FloodPolynomial.floodPolynomial (pathGraph n)).reverse.coeff 1 =
        (FloodPolynomial.floodPolynomial H).reverse.coeff 1 := by rw [hr]
    have h2 : (FloodPolynomial.floodPolynomial (pathGraph n)).reverse.coeff 2 =
        (FloodPolynomial.floodPolynomial H).reverse.coeff 2 := by rw [hr]
    rw [reverse_coeff_one, reverse_coeff_one] at h1
    have e1 := twice_reverse_coeff_two (pathGraph n) (by simp; omega)
    have e2 := twice_reverse_coeff_two H (by simpa using hd2)
    rw [h1] at e1
    have hT : triggers H = triggers (pathGraph n) := by
      rw [h2] at e1
      linarith
    have hE : eligible H = (n : ℤ) - 2 := by rw [← h1]; exact eligible_path n (by omega)
    have hT' : triggers H = (n : ℤ) - 3 := by rw [hT]; exact triggers_path n hn
    have hL : (isolatedOrLeafFinset H).card ≤ 1 := by
      unfold eligible at hE
      simp only [Fintype.card_fin] at hE
      omega
    exact triggers_ne_eligible_sub_one H hL (by rw [hE, hT']; ring)
  · rcases path_factor_of_order_le_one (m := m) (by omega) (by omega) H h with h' | h'
    · omega
    · omega

end FloodPolynomial
