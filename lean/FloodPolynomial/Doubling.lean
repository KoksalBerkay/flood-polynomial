import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

namespace FloodPolynomial

open Polynomial

/-- The sizes of the successive cycles in an iterated doubling. -/
def doublingLengths (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 => m :: doublingLengths (2 * m) r

/-- The product contributed by a list of cycle sizes after substitution. -/
noncomputable def cycleFactors : List ℕ → ℤ[X]
  | [] => 1
  | k :: ks => (1 + X ^ k) * cycleFactors ks

private theorem coeff_cycleFactors_cons (k d : ℕ) (ks : List ℕ) :
    (cycleFactors (k :: ks)).coeff d =
      (cycleFactors ks).coeff d +
        if k ≤ d then (cycleFactors ks).coeff (d - k) else 0 := by
  rw [cycleFactors, add_mul, one_mul, coeff_add, coeff_X_pow_mul']

private theorem coeff_cycleFactors_nonneg (ks : List ℕ) (d : ℕ) :
    0 ≤ (cycleFactors ks).coeff d := by
  induction ks generalizing d with
  | nil => simp [cycleFactors, coeff_one]; split <;> omega
  | cons k ks ih =>
    rw [coeff_cycleFactors_cons]
    split <;> exact add_nonneg (ih d) (by first | exact ih _ | omega)

private theorem coeff_cycleFactors_zero (ks : List ℕ) (h : ∀ k ∈ ks, 0 < k) :
    (cycleFactors ks).coeff 0 = 1 := by
  induction ks with
  | nil => simp [cycleFactors]
  | cons k ks ih =>
    have hk := h k (by simp)
    rw [coeff_cycleFactors_cons, if_neg (by omega), add_zero]
    exact ih (fun j hj => h j (by simp [hj]))

private theorem coeff_cycleFactors_low (ks : List ℕ) {d : ℕ}
    (hd : 0 < d) (h : ∀ k ∈ ks, d < k) : (cycleFactors ks).coeff d = 0 := by
  induction ks with
  | nil => simp [cycleFactors, coeff_one, show d ≠ 0 by omega]
  | cons k ks ih =>
    have hk := h k (by simp)
    rw [coeff_cycleFactors_cons, if_neg (by omega), add_zero]
    exact ih (fun j hj => h j (by simp [hj]))

private theorem first_factor (m n k : ℕ) (ks : List ℕ)
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hs : ∀ j ∈ ks, k ≤ j)
    (h : (1 - X ^ m) * cycleFactors (k :: ks) = (1 - X ^ n : ℤ[X])) : k = m := by
  have atCoeff (d : ℕ) (hd : 0 < d) :
      (cycleFactors (k :: ks)).coeff d -
        (if m ≤ d then (cycleFactors (k :: ks)).coeff (d - m) else 0) =
      -(if d = n then 1 else 0) := by
    have hc := congrArg (fun p : ℤ[X] => p.coeff d) h
    simpa [sub_mul, coeff_sub, coeff_X_pow_mul', coeff_one, coeff_X_pow,
      show d ≠ 0 by omega] using hc
  have hc₀ : (cycleFactors ks).coeff 0 = 1 :=
    coeff_cycleFactors_zero ks (fun j hj => by have := hs j hj; omega)
  have hck : 0 < (cycleFactors (k :: ks)).coeff k := by
    rw [coeff_cycleFactors_cons, if_pos le_rfl, Nat.sub_self, hc₀]
    have := coeff_cycleFactors_nonneg ks k
    omega
  have hmk : m ≤ k := by
    by_contra! hkm
    have hc := atCoeff k hk
    rw [if_neg (by omega), sub_zero] at hc
    split at hc <;> omega
  have hmn : m ≤ n := by
    by_contra! hnm
    have hc := atCoeff n hn
    rw [if_neg (by omega), sub_zero, if_pos rfl] at hc
    have := coeff_cycleFactors_nonneg (k :: ks) n
    omega
  have hne : m ≠ n := by
    intro he
    subst n
    have hfactor : (1 - X ^ m : ℤ[X]) ≠ 0 := by
      intro he
      have hc := congrArg (fun p : ℤ[X] => p.coeff m) he
      simp [coeff_sub, coeff_one, coeff_X_pow, show m ≠ 0 by omega] at hc
    have hp : cycleFactors (k :: ks) = 1 :=
      mul_left_cancel₀ hfactor (h.trans (mul_one _).symm)
    rw [hp, coeff_one, if_neg (by omega)] at hck
    omega
  by_contra hkm
  have hlt : m < k := by omega
  have hc := atCoeff m hm
  have hp := coeff_cycleFactors_low (k :: ks) hm (fun j hj => by
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hlt
    · exact hlt.trans_le (hs j hj))
  have hz := coeff_cycleFactors_zero (k :: ks) (fun j hj => by
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hk
    · exact hk.trans_le (hs j hj))
  rw [hp, if_pos le_rfl, Nat.sub_self, hz, if_neg hne] at hc
  omega

/-- A factorization of a difference of two monomials forces successive doublings. -/
theorem cycleFactors_classify (ks : List ℕ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hpos : ∀ k ∈ ks, 0 < k) (hs : ks.Pairwise (· ≤ ·))
    (h : (1 - X ^ m) * cycleFactors ks = (1 - X ^ n : ℤ[X])) :
    ∃ r, n = m * 2 ^ r ∧ ks = doublingLengths m r := by
  induction ks generalizing m with
  | nil =>
    have hc := congrArg (fun p : ℤ[X] => p.coeff m) h
    simp [cycleFactors, coeff_sub, coeff_X_pow] at hc
    have he : n = m := by
      by_contra hne
      have hmn : m ≠ n := Ne.symm hne
      simp [hmn] at hc
    exact ⟨0, by simpa, rfl⟩
  | cons k ks ih =>
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hs
    have he := first_factor m n k ks hm hn (hpos k (by simp)) horder h
    subst k
    have combine : ((1 - X ^ m) * (1 + X ^ m) : ℤ[X]) = 1 - X ^ (2 * m) := by
      rw [Nat.mul_comm 2 m, pow_mul]
      ring
    rw [cycleFactors, ← mul_assoc, combine] at h
    obtain ⟨r, hr, hks⟩ := ih (2 * m) (by omega)
      (fun k hk => hpos k (by simp [hk])) htail h
    refine ⟨r + 1, ?_, by simp [doublingLengths, hks]⟩
    rw [hr, pow_succ]
    ring

/-- Each sequence of successive doublings gives the required polynomial identity. -/
theorem cycleFactors_doubling (m r : ℕ) :
    (1 - X ^ m) * cycleFactors (doublingLengths m r) = (1 - X ^ (m * 2 ^ r) : ℤ[X]) := by
  induction r generalizing m with
  | zero => simp [doublingLengths, cycleFactors]
  | succ r ih =>
    have combine : ((1 - X ^ m) * (1 + X ^ m) : ℤ[X]) = 1 - X ^ (2 * m) := by
      rw [Nat.mul_comm 2 m, pow_mul]
      ring
    rw [doublingLengths, cycleFactors, ← mul_assoc, combine, ih]
    congr 2
    rw [pow_succ]
    ring

/-- `(1 + X^m) Φ` has a nonzero coefficient at `X^m`, so it is never `1 + X^n` with `m < n`. -/
theorem one_add_mul_cycleFactors_ne (ks : List ℕ) (hks : ∀ k ∈ ks, 0 < k) {m n : ℕ}
    (hm : 0 < m) (hmn : m < n) : (1 + X ^ m) * cycleFactors ks ≠ (1 + X ^ n : ℤ[X]) := by
  intro h
  have hc := congrArg (fun p : ℤ[X] => p.coeff m) h
  simp only [add_mul, one_mul, coeff_add, coeff_X_pow_mul', le_refl, if_true, Nat.sub_self,
    coeff_one, coeff_X_pow] at hc
  rw [coeff_cycleFactors_zero ks hks, if_neg (by omega), if_neg (by omega)] at hc
  have := coeff_cycleFactors_nonneg ks m
  omega

end FloodPolynomial
