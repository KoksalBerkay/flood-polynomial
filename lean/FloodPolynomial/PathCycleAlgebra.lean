import FloodPolynomial.Source.Cycles
import FloodPolynomial.Doubling
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Tactic.FieldSimp

namespace FloodPolynomial

open Polynomial SimpleGraph
open Papers.arxiv_2504_04233

private noncomputable def P (n : ℕ) : ℤ[X] := Papers.arxiv_2504_04233.floodPolynomial (pathGraph n)
private noncomputable def C (n : ℕ) : ℤ[X] := Papers.arxiv_2504_04233.floodPolynomial (cycleGraph n)

private theorem P_rec (n : ℕ) (hn : 0 < n) : P (n + 2) = X * P (n + 1) + X * P n :=
  floodPolynomial_pathGraph_add_two hn

private theorem C_rec (n : ℕ) (hn : 3 ≤ n) : C (n + 2) = X * C (n + 1) + X * C n :=
  floodPolynomial_cycleGraph_add_two hn

section Evaluation

variable {K : Type*} [Field K] (a b x : K)
variable (hadd : a + b = x) (hmul : a * b = -x)

include hadd hmul in
private theorem square_roots : a ^ 2 = x * a + x ∧ b ^ 2 = x * b + x := by
  constructor
  · linear_combination a * hadd - hmul
  · linear_combination b * hadd - hmul

private noncomputable def atX (x : K) : ℤ[X] →+* K := eval₂RingHom (Int.castRingHom K) x

private theorem pow_step_of_square {t x : K} (he : t ^ 2 = x * t + x) (n : ℕ) :
    t ^ (n + 2) = x * t ^ (n + 1) + x * t ^ n := by
  rw [show t ^ (n + 2) = t ^ n * t ^ 2 from pow_add _ _ _, he, pow_succ]
  ring

include hadd hmul in
theorem eval_path_roots (n : ℕ) (hn : 0 < n) :
    (a - b) * atX x (P n) = x * (a ^ n - b ^ n) := by
  obtain ⟨ha, hb⟩ := square_roots a b x hadd hmul
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · omega
    · simp [P, atX]
      ring
    · simp [P, atX, floodPolynomial_pathGraph_two, ha, hb]
      ring
    · rw [P_rec (n + 1) (by omega), map_add, map_mul, map_mul]
      have hx : atX x Polynomial.X = x := by simp [atX]
      rw [hx, pow_step_of_square ha (n + 1), pow_step_of_square hb (n + 1)]
      linear_combination x * ih (n + 1 + 1) (by omega) (by omega) +
        x * ih (n + 1) (by omega) (by omega)

include hadd hmul in
theorem eval_cycle_roots (n : ℕ) (hn : 3 ≤ n) :
    atX x (C n) = a ^ n + b ^ n := by
  obtain ⟨ha, hb⟩ := square_roots a b x hadd hmul
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h3 : n = 3
    · subst n
      simp only [C, floodPolynomial_cycleGraph_three, map_add, map_mul, map_pow, map_ofNat,
        show atX x Polynomial.X = x by simp [atX]]
      calc
        x ^ 3 + 3 * x ^ 2 = (a + b) ^ 3 - 3 * (a * b) * (a + b) := by
          rw [hadd, hmul]
          ring
        _ = a ^ 3 + b ^ 3 := by ring
    by_cases h4 : n = 4
    · subst n
      simp only [C, floodPolynomial_cycleGraph_four, map_add, map_mul, map_pow, map_ofNat,
        show atX x Polynomial.X = x by simp [atX]]
      calc
        x ^ 4 + 4 * x ^ 3 + 2 * x ^ 2 =
            (a + b) ^ 4 - 4 * (a * b) * (a + b) ^ 2 + 2 * (a * b) ^ 2 := by
          rw [hadd, hmul]
          ring
        _ = a ^ 4 + b ^ 4 := by ring
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 + 2 := ⟨n - 5, by omega⟩
    rw [C_rec (k + 3) (by omega), map_add, map_mul, map_mul,
      show atX x Polynomial.X = x by simp [atX],
      ih (k + 3 + 1) (by omega) (by omega), ih (k + 3) (by omega) (by omega),
      pow_step_of_square ha (k + 3), pow_step_of_square hb (k + 3)]
    ring

end Evaluation

open scoped RatFunc

private noncomputable def t : ℚ⟮X⟯ := RatFunc.X
private noncomputable def a : ℚ⟮X⟯ := -(1 + t) / t
private noncomputable def b : ℚ⟮X⟯ := a * t
private noncomputable def x : ℚ⟮X⟯ := a + b

private theorem t_ne_zero : t ≠ 0 := RatFunc.X_ne_zero

private theorem t_transcendental : Transcendental ℚ t := by
  convert RatFunc.transcendental_X (K := ℚ) <;> first | rfl | exact Subsingleton.elim _ _

private theorem t_ne_const (c : ℚ) : t ≠ algebraMap ℚ ℚ⟮X⟯ c := by
  intro h
  exact t_transcendental
    (show IsAlgebraic ℚ t from h.symm ▸ isAlgebraic_algebraMap c)

private theorem one_add_t_ne_zero : 1 + t ≠ 0 := by
  intro h
  exact t_ne_const (-1) (by push_cast; linear_combination h)

private theorem a_ne_zero : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_add_t_ne_zero) t_ne_zero

private theorem x_ne_zero : x ≠ 0 := by
  have he : x = a * (1 + t) := by unfold x b; ring
  rw [he]
  exact mul_ne_zero a_ne_zero one_add_t_ne_zero

private theorem b_relation : a * b = -x := by
  change a * (a * t) = -(a + a * t)
  unfold a
  field_simp [t_ne_zero]
  ring

private theorem x_times_t : x * t = -(1 + t) ^ 2 := by
  change (a + a * t) * t = -(1 + t) ^ 2
  unfold a
  field_simp [t_ne_zero]
  ring

private theorem x_transcendental : Transcendental ℚ x := by
  intro hx
  let E := IntermediateField.adjoin ℚ {x}
  let y : E := ⟨x, IntermediateField.subset_adjoin ℚ {x} (by simp)⟩
  haveI : Algebra.IsAlgebraic ℚ E := by
    convert IntermediateField.isAlgebraic_adjoin_simple (K := ℚ) hx.isIntegral <;> rfl
  have ht : IsAlgebraic E t := by
    refine ⟨X ^ 2 + Polynomial.C (y + 2) * X + 1, ?_, ?_⟩
    · intro h
      have hc := congrArg (fun p : E[X] => p.coeff 2) h
      simp [coeff_X_pow, coeff_one] at hc
    · simp [y, IntermediateField.algebraMap_apply]
      have h2 : ((2 : E) : ℚ⟮X⟯) = 2 := rfl
      rw [h2]
      linear_combination x_times_t
  exact t_transcendental (IsAlgebraic.restrictScalars ℚ ht)

private theorem at_rat_injective (z : ℚ⟮X⟯) (hz : Transcendental ℚ z) :
    Function.Injective (atX z) := by
  have hc : atX z = (aeval z).toRingHom.comp (mapRingHom (Int.castRingHom ℚ)) := by
    apply Polynomial.ringHom_ext
    · intro n
      simp [atX]
    · simp [atX]
  intro p q h
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply (transcendental_iff_injective.mp hz)
  rw [hc] at h
  exact h

/-- Product of the flood polynomials of cycles of the listed sizes. -/
noncomputable def cyclePolynomialProduct (ks : List ℕ) : ℤ[X] := (ks.map C).prod

private theorem eval_C_prod (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) :
    atX x (cyclePolynomialProduct ks) = a ^ ks.sum * atX t (cycleFactors ks) := by
  induction ks with
  | nil => simp [cycleFactors, cyclePolynomialProduct]
  | cons k ks ih =>
    have hk := hks k (by simp)
    have htail : ∀ j ∈ ks, 3 ≤ j := fun j hj => hks j (by simp [hj])
    have hkc := eval_cycle_roots a b x rfl b_relation k hk
    have ht : atX t Polynomial.X = t := by simp [atX]
    simp only [cyclePolynomialProduct, List.map_cons, List.prod_cons, map_mul,
      List.sum_cons, pow_add, cycleFactors, map_add, map_one, map_pow, ht] at ih ⊢
    rw [hkc, ih htail]
    unfold b
    rw [mul_pow]
    ring

/-- The graph-polynomial factorization yields the monomial identity after substitution. -/
theorem path_cycle_equation_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) (hsum : n = m + ks.sum) :
    P n = P m * cyclePolynomialProduct ks ↔
      (1 - X ^ m) * cycleFactors ks = (1 - X ^ n : ℤ[X]) := by
  have ht : atX t Polynomial.X = t := by simp [atX]
  have hx := at_rat_injective x x_transcendental
  have hti := at_rat_injective t t_transcendental
  have hd : a - b ≠ 0 := by
    rw [show a - b = a * (1 - t) by unfold b; ring]
    exact mul_ne_zero a_ne_zero (sub_ne_zero.mpr (Ne.symm (by simpa using t_ne_const 1)))
  have scale_ne_zero : x * a ^ n ≠ 0 := mul_ne_zero x_ne_zero (pow_ne_zero _ a_ne_zero)
  have hp (k : ℕ) (hk : 0 < k) :
      (a - b) * atX x (P k) = x * a ^ k * (1 - t ^ k) := by
    rw [eval_path_roots a b x rfl b_relation k hk]
    unfold b
    rw [mul_pow]
    ring
  have normprod :
      (a - b) * atX x (P m * cyclePolynomialProduct ks) =
        (x * a ^ n) * ((1 - t ^ m) * atX t (cycleFactors ks)) := by
    rw [map_mul, ← mul_assoc, hp m hm, eval_C_prod ks hks, hsum, pow_add]
    ring
  have norm :
      atX t ((1 - X ^ m) * cycleFactors ks) =
        (1 - t ^ m) * atX t (cycleFactors ks) := by simp [ht]
  have norm' : atX t (1 - X ^ n) = 1 - t ^ n := by simp [ht]
  constructor
  · intro h
    apply hti
    rw [norm, norm']
    apply mul_left_cancel₀ scale_ne_zero
    rw [← normprod, ← h, hp n hn]
  · intro h
    apply hx
    apply mul_left_cancel₀ hd
    rw [hp n hn, normprod, ← norm, h, norm']

/-- The cycle analogue of `path_cycle_equation_iff`, in the direction used: a factorization of a
cycle polynomial by a cycle and further cycles gives `(1 + X^m) Φ = 1 + X^n`. -/
theorem cycle_cycle_equation {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) (hsum : n = m + ks.sum)
    (h : Papers.arxiv_2504_04233.floodPolynomial (cycleGraph n) =
      Papers.arxiv_2504_04233.floodPolynomial (cycleGraph m) * cyclePolynomialProduct ks) :
    (1 + X ^ m) * cycleFactors ks = (1 + X ^ n : ℤ[X]) := by
  have ht : atX t Polynomial.X = t := by simp [atX]
  have hti := at_rat_injective t t_transcendental
  have hc (k : ℕ) (hk : 3 ≤ k) : atX x (C k) = a ^ k * (1 + t ^ k) := by
    rw [eval_cycle_roots a b x rfl b_relation k hk]
    unfold b
    rw [mul_pow]
    ring
  have hx := congrArg (atX x) h
  change atX x (C n) = atX x (C m * cyclePolynomialProduct ks) at hx
  rw [map_mul, hc n hn, hc m hm, eval_C_prod ks hks, hsum, pow_add] at hx
  apply hti
  have hscale : a ^ m * a ^ ks.sum ≠ 0 := mul_ne_zero (pow_ne_zero _ a_ne_zero)
    (pow_ne_zero _ a_ne_zero)
  simp only [map_mul, map_add, map_one, map_pow, ht]
  apply mul_left_cancel₀ hscale
  rw [hsum, pow_add]
  linear_combination -hx

end FloodPolynomial
