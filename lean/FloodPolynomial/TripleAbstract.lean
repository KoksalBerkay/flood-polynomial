import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

/-! # The finite core of the third-coefficient formula

A three-element dry set is described by the degrees of its vertices, capped at four, and by
the three adjacencies inside it. Every quantity in the third-coefficient formula depends only
on this data, and the identity between them is checked over all `5 ^ 3 * 2 ^ 3` cases. -/

namespace FloodPolynomial.TripleAbstract

/-- Adjacency inside a triple, from the three pair bits `01`, `02`, `12`. -/
def adj (x y z : Bool) : Fin 3 → Fin 3 → Bool :=
  ![![false, x, y], ![x, false, z], ![y, z, false]]

/-- Number of neighbors of `i` inside `T`. -/
def inner (e : Fin 3 → Fin 3 → Bool) (T : Finset (Fin 3)) (i : Fin 3) : ℕ :=
  (T.filter fun j => e i j = true).card

/-- `T` is stuck: each of its vertices has at most one neighbor outside `T`. -/
def stuck (d : Fin 3 → ℕ) (e : Fin 3 → Fin 3 → Bool) (T : Finset (Fin 3)) : Prop :=
  ∀ i ∈ T, d i - inner e T i ≤ 1

instance (d : Fin 3 → ℕ) (e : Fin 3 → Fin 3 → Bool) (T : Finset (Fin 3)) :
    Decidable (stuck d e T) := by unfold stuck; infer_instance

/-- The complement of the triple floods: no nonempty part of it is stuck. -/
def floods (d : Fin 3 → ℕ) (e : Fin 3 → Fin 3 → Bool) : Prop :=
  ∀ T ∈ (Finset.univ : Finset (Fin 3)).powerset, T.Nonempty → ¬ stuck d e T

instance (d : Fin 3 → ℕ) (e : Fin 3 → Fin 3 → Bool) : Decidable (floods d e) := by
  unfold floods; infer_instance

/-- Every vertex of the triple has degree at least two. -/
def elig (d : Fin 3 → ℕ) : Prop := ∀ i, 2 ≤ d i

/-- Pairs inside the triple that are triggers. -/
def trig (d : Fin 3 → ℕ) (e : Fin 3 → Fin 3 → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin 3)).powersetCard 2 |>.filter fun P =>
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ e i j = true ∧ d i = 2 ∧ d j = 2).card

/-- Twice the number of edges inside the triple. -/
def edgeSum (e : Fin 3 → Fin 3 → Bool) : ℕ := Finset.univ.sum fun i => inner e Finset.univ i

/-- Induced path on three vertices of degree two. -/
def isP (d : Fin 3 → ℕ) (e : Fin 3 → Fin 3 → Bool) : Prop := edgeSum e = 4 ∧ ∀ i, d i = 2

/-- Triangle on three vertices of degree two, i.e. a triangle component. -/
def isK (d : Fin 3 → ℕ) (e : Fin 3 → Fin 3 → Bool) : Prop := edgeSum e = 6 ∧ ∀ i, d i = 2

/-- Triangle whose degrees are at most three, with at most one of degree two. -/
def isTau (d : Fin 3 → ℕ) (e : Fin 3 → Fin 3 → Bool) : Prop :=
  edgeSum e = 6 ∧ (∀ i, d i ≤ 3) ∧ ((Finset.univ : Finset (Fin 3)).filter fun i => d i = 2).card ≤ 1

/-- Induced path whose ends have degree two and whose middle has degree three. -/
def isPi (d : Fin 3 → ℕ) (e : Fin 3 → Fin 3 → Bool) : Prop :=
  edgeSum e = 4 ∧ ∀ i, d i = inner e Finset.univ i + 1

instance (d : Fin 3 → ℕ) : Decidable (elig d) := by unfold elig; infer_instance
instance (d : Fin 3 → ℕ) (e : Fin 3 → Fin 3 → Bool) : Decidable (isP d e) := by
  unfold isP; infer_instance
instance (d : Fin 3 → ℕ) (e : Fin 3 → Fin 3 → Bool) : Decidable (isK d e) := by
  unfold isK; infer_instance
instance (d : Fin 3 → ℕ) (e : Fin 3 → Fin 3 → Bool) : Decidable (isTau d e) := by
  unfold isTau; infer_instance
instance (d : Fin 3 → ℕ) (e : Fin 3 → Fin 3 → Bool) : Decidable (isPi d e) := by
  unfold isPi; infer_instance

/-- The signed count of one triple. -/
def rhs (d : Fin 3 → ℕ) (e : Fin 3 → Fin 3 → Bool) : ℤ :=
  (if elig d then 1 - (trig d e : ℤ) else 0) + (if isP d e then 1 else 0) +
    2 * (if isK d e then 1 else 0) - (if isTau d e then 1 else 0) -
    (if isPi d e then 1 else 0)

/-- The identity for capped degrees, checked case by case. -/
theorem identity_capped : ∀ (a b c : Fin 5) (x y z : Bool),
    (∀ i, inner (adj x y z) Finset.univ i ≤ (![(a : ℕ), b, c] : Fin 3 → ℕ) i) →
    (if floods ![(a : ℕ), b, c] (adj x y z) then (1 : ℤ) else 0) =
      rhs ![(a : ℕ), b, c] (adj x y z) := by
  decide +kernel

end FloodPolynomial.TripleAbstract
