import FloodPolynomial.ThirdCoefficient
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Only the signed combination is determined

Three pairs of graphs with equal flood polynomials show that a real linear combination of the
four triple counts in `tripleSignature` is determined by the flood polynomial only when it is a
multiple of `p + 2 κ - τ - π`. -/

namespace FloodPolynomial

open Polynomial

/-- The graph on `Fin n` with the listed edges. -/
def edgeGraph (n : ℕ) (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj v w := v ≠ w ∧ ((v, w) ∈ edges ∨ (w, v) ∈ edges)
  symm := ⟨fun _ _ ⟨h, q⟩ => ⟨h.symm, q.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (edges : List (Fin n × Fin n)) : DecidableRel (edgeGraph n edges).Adj :=
  fun v w => inferInstanceAs (Decidable (v ≠ w ∧ ((v, w) ∈ edges ∨ (w, v) ∈ edges)))

theorem floodPolynomial_eq_of_floodCount {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : ∀ k ≤ Fintype.card V, floodCount G k = floodCount H k) :
    floodPolynomial G = floodPolynomial H := by
  ext k
  rw [coeff_floodPolynomial_eq_floodCount, coeff_floodPolynomial_eq_floodCount]
  by_cases hk : k ≤ Fintype.card V
  · rw [h k hk]
  · rw [floodCount_eq_zero G (by omega), floodCount_eq_zero H (by omega)]

/-- The complete graph on four vertices. -/
def completeFour : SimpleGraph (Fin 4) :=
  edgeGraph 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The complete graph on four vertices with one edge removed. -/
def diamond : SimpleGraph (Fin 4) := edgeGraph 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]

/-- Two connected graphs on six vertices. -/
def sixA : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 2), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3)]

def sixB : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 3), (0, 5), (1, 2), (1, 3), (1, 4), (2, 4)]

/-- The path on six vertices and the disjoint union of a path and a triangle. -/
def pathSix : SimpleGraph (Fin 6) := edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]

def pathThreeTriangle : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (3, 4), (4, 5), (3, 5)]

instance : DecidableRel completeFour.Adj := inferInstanceAs (DecidableRel (edgeGraph 4 _).Adj)
instance : DecidableRel diamond.Adj := inferInstanceAs (DecidableRel (edgeGraph 4 _).Adj)
instance : DecidableRel sixA.Adj := inferInstanceAs (DecidableRel (edgeGraph 6 _).Adj)
instance : DecidableRel sixB.Adj := inferInstanceAs (DecidableRel (edgeGraph 6 _).Adj)
instance : DecidableRel pathSix.Adj := inferInstanceAs (DecidableRel (edgeGraph 6 _).Adj)
instance : DecidableRel pathThreeTriangle.Adj :=
  inferInstanceAs (DecidableRel (edgeGraph 6 _).Adj)

/-- The four triple counts `(p, κ, τ, π)` of a graph. -/
def configCounts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ × ℕ × ℕ × ℕ :=
  (tripleCount (IsDegTwoPath G), tripleCount (IsDegTwoTriangle G),
    tripleCount (IsLowTriangle G), tripleCount (IsLowPath G))

theorem floodCount_four : ∀ k : Fin 5, floodCount completeFour k = floodCount diamond k := by
  decide +kernel

theorem floodCount_sixAB : ∀ k : Fin 7, floodCount sixA k = floodCount sixB k := by
  decide +kernel

theorem floodCount_sixPath :
    ∀ k : Fin 7, floodCount pathSix k = floodCount pathThreeTriangle k := by
  decide +kernel

theorem floodPolynomial_completeFour_eq : floodPolynomial completeFour = floodPolynomial diamond :=
  floodPolynomial_eq_of_floodCount _ _ fun k hk => floodCount_four ⟨k, by simp at hk; omega⟩

theorem floodPolynomial_sixA_eq : floodPolynomial sixA = floodPolynomial sixB :=
  floodPolynomial_eq_of_floodCount _ _ fun k hk => floodCount_sixAB ⟨k, by simp at hk; omega⟩

theorem floodPolynomial_pathSix_eq :
    floodPolynomial pathSix = floodPolynomial pathThreeTriangle :=
  floodPolynomial_eq_of_floodCount _ _ fun k hk => floodCount_sixPath ⟨k, by simp at hk; omega⟩

theorem configCounts_completeFour : configCounts completeFour = (0, 0, 4, 0) := by decide +kernel
theorem configCounts_diamond : configCounts diamond = (0, 0, 2, 2) := by decide +kernel
theorem configCounts_sixA : configCounts sixA = (1, 0, 0, 3) := by decide +kernel
theorem configCounts_sixB : configCounts sixB = (0, 0, 0, 2) := by decide +kernel
theorem configCounts_pathSix : configCounts pathSix = (2, 0, 0, 0) := by decide +kernel
theorem configCounts_pathThreeTriangle : configCounts pathThreeTriangle = (0, 1, 0, 0) := by
  decide +kernel

/-- A real linear combination of the four triple counts that agrees on all pairs of graphs with
equal flood polynomials is a multiple of `p + 2 κ - τ - π`. -/
theorem signature_weights (wP wK wT wPi : ℝ)
    (inv : ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj],
      floodPolynomial G = floodPolynomial H →
      wP * (configCounts G).1 + wK * (configCounts G).2.1 + wT * (configCounts G).2.2.1 +
          wPi * (configCounts G).2.2.2 =
        wP * (configCounts H).1 + wK * (configCounts H).2.1 + wT * (configCounts H).2.2.1 +
          wPi * (configCounts H).2.2.2) :
    wK = 2 * wP ∧ wT = -wP ∧ wPi = -wP := by
  have h1 := inv 4 completeFour diamond floodPolynomial_completeFour_eq
  have h2 := inv 6 sixA sixB floodPolynomial_sixA_eq
  have h3 := inv 6 pathSix pathThreeTriangle floodPolynomial_pathSix_eq
  rw [configCounts_completeFour, configCounts_diamond] at h1
  rw [configCounts_sixA, configCounts_sixB] at h2
  rw [configCounts_pathSix, configCounts_pathThreeTriangle] at h3
  norm_num at h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith⟩

end FloodPolynomial
