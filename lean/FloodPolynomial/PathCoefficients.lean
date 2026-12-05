import FloodPolynomial.Source.Paths
import FloodPolynomial.SourceBridge
import Mathlib.Tactic.NormNum

namespace FloodPolynomial

open Polynomial SimpleGraph Papers.arxiv_2504_04233

private noncomputable def p (n : ℕ) : ℤ[X] :=
  Papers.arxiv_2504_04233.floodPolynomial (pathGraph n)

private noncomputable def q (n : ℕ) : ℤ[X] := (p n).reverse

private theorem p_degree (n : ℕ) : (p n).natDegree = n := by
  simp [p]

private theorem q_zero_coeff (n : ℕ) : (q n).coeff 0 = 1 := by
  rw [q, coeff_zero_reverse]
  exact monic_floodPolynomial (pathGraph n)

private theorem q_coeff (n j : ℕ) (hj : j ≤ n) : (q n).coeff j = (p n).coeff (n - j) := by
  rw [q, coeff_reverse, p_degree, revAt_le hj]

private theorem p_one : p 1 = X := floodPolynomial_pathGraph_one
private theorem p_two : p 2 = X ^ 2 := floodPolynomial_pathGraph_two

private theorem q_coeff_one_rec (n : ℕ) (hn : 0 < n) :
    (q (n + 2)).coeff 1 = (q (n + 1)).coeff 1 + 1 := by
  rw [q_coeff (n + 2) 1 (by omega), show n + 2 - 1 = n + 1 by omega]
  rw [show p (n + 2) = X * p (n + 1) + X * p n from floodPolynomial_pathGraph_add_two hn,
    coeff_add, coeff_X_mul, coeff_X_mul, q_coeff (n + 1) 1 (by omega)]
  have := q_zero_coeff n
  rw [q_coeff n 0 (by omega), Nat.sub_zero] at this
  simpa using congrArg (fun a => (p (n + 1)).coeff n + a) this

private theorem q_coeff_two_rec (j : ℕ) :
    (q (j + 3)).coeff 2 = (q (j + 2)).coeff 2 + (q (j + 1)).coeff 1 := by
  have h3 : p (j + 3) = X * p (j + 2) + X * p (j + 1) :=
    floodPolynomial_pathGraph_add_two (n := j + 1) (by omega)
  rw [q_coeff (j + 3) 2 (by omega), q_coeff (j + 2) 2 (by omega),
    q_coeff (j + 1) 1 (by omega), show j + 3 - 2 = j + 1 by omega,
    show j + 2 - 2 = j by omega, show j + 1 - 1 = j by omega, h3, coeff_add,
    coeff_X_mul, coeff_X_mul]

private theorem q_coeff_one_aux (k : ℕ) : (q (k + 2)).coeff 1 = (k : ℤ) := by
  induction k with
  | zero =>
    rw [q_coeff 2 1 (by omega), p_two, coeff_X_pow]
    norm_num
  | succ k ih =>
    rw [q_coeff_one_rec (k + 1) (by omega), show k + 1 + 1 = k + 2 by omega, ih]
    push_cast
    ring

private theorem q_coeff_one (n : ℕ) (hn : 2 ≤ n) : (q n).coeff 1 = (n : ℤ) - 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [q_coeff_one_aux]
  push_cast
  ring

private theorem q_coeff_two_aux (k : ℕ) :
    2 * (q (k + 3)).coeff 2 = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero =>
    rw [q_coeff 3 2 (by omega)]
    have h3 : p 3 = X * p 2 + X * p 1 :=
      floodPolynomial_pathGraph_add_two (n := 1) (by omega)
    rw [h3, p_one, p_two]
    simp [coeff_X_mul, coeff_X_pow, coeff_X]
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 1) + 3 by rfl, q_coeff_two_rec (k + 1),
      show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega,
      q_coeff_one_aux, mul_add, ih]
    push_cast
    ring

private theorem q_coeff_two (n : ℕ) (hn : 3 ≤ n) :
    2 * (q n).coeff 2 = ((n : ℤ) - 3) * ((n : ℤ) - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [q_coeff_two_aux]
  push_cast
  ring

/-- A path of order at least two has exactly its interior vertices eligible. -/
theorem eligible_path (n : ℕ) (hn : 2 ≤ n) :
    eligible (pathGraph n) = (n : ℤ) - 2 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [← reverse_coeff_one]
  rw [floodPolynomial_eq_source]
  exact q_coeff_one n hn

/-- For paths the triggers are the edges between consecutive interior vertices. -/
theorem triggers_path (n : ℕ) (hn : 3 ≤ n) :
    triggers (pathGraph n) = (n : ℤ) - 3 := by
  have he := twice_reverse_coeff_two (pathGraph n) (by simp; omega)
  rw [floodPolynomial_eq_source, eligible_path n (by omega)] at he
  change 2 * (q n).coeff 2 = ((n : ℤ) - 2) * ((n : ℤ) - 2 - 1) -
    2 * triggers (pathGraph n) at he
  nlinarith [q_coeff_two n hn]

end FloodPolynomial
