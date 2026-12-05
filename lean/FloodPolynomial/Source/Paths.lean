import FloodPolynomial.Source.DryCounts

/- Adapted from Google DeepMind, formal-papers-2025, arxiv/2504.04233.
   The Lean source is distributed under Apache-2.0. The source paper is
   Saoub, Weselcouch, Wilhoit, and Wills, arXiv:2504.04233 (CC BY 4.0).
   Imports and selected proofs were adapted for Lean 4.31.
-/

namespace Papers.arxiv_2504_04233

open SimpleGraph

/-- The parallel path flooding condition directly on vertices of `SimpleGraph.pathGraph n`:
whenever `1 ≤ n`, both endpoints belong to `C`, and every consecutive pair `{i, i + 1}` intersects
`C`. -/
def HasPathFloodProperty {n : ℕ} (C : Set (Fin n)) : Prop :=
  (∀ hn : 1 ≤ n, ⟨0, hn⟩ ∈ C ∧ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∈ C) ∧
    ∀ (i : ℕ) (hi : i + 1 < n), ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ C ∨ ⟨i + 1, hi⟩ ∈ C

lemma hasPathFloodProperty_def {n : ℕ} (C : Set (Fin n)) :
    HasPathFloodProperty C =
      ((∀ hn : 1 ≤ n, ⟨0, hn⟩ ∈ C ∧ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∈ C) ∧
        ∀ (i : ℕ) (hi : i + 1 < n), ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ C ∨ ⟨i + 1, hi⟩ ∈ C) := rfl

@[grind =] lemma hasPathFloodProperty_iff {n : ℕ} {C : Set (Fin n)} :
    HasPathFloodProperty C ↔
      (∀ hn : 1 ≤ n, ⟨0, hn⟩ ∈ C ∧ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∈ C) ∧
        ∀ (i : ℕ) (hi : i + 1 < n), ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ C ∨ ⟨i + 1, hi⟩ ∈ C := Iff.rfl
/-- A subset `C` of `Fin n` floods `SimpleGraph.pathGraph n` iff it satisfies
`HasPathFloodProperty`. -/
theorem isFloodingCascadeSet_pathGraph_iff {n : ℕ} {C : Set (Fin n)} :
    IsFloodingCascadeSet (pathGraph n) C ↔ HasPathFloodProperty C := by
  constructor

  · intro hC
    have fend (a : Fin n) (ha : a.val = 0 ∨ a.val + 1 = n) : a ∈ C := by
      by_contra hn
      apply not_isFloodingCascadeSet_of_disjoint_unstable (T := {a})
        (Set.singleton_nonempty a) ?_ ?_ hC
      · simpa [Set.disjoint_singleton_right] using hn
      · intro x hx
        obtain rfl := Set.mem_singleton_iff.mp hx
        intro u hu v hv
        apply Fin.ext
        have hu' := pathGraph_adj.mp hu.1
        have hv' := pathGraph_adj.mp hv.1
        have hul := u.isLt
        have hvl := v.isLt
        omega
    refine ⟨fun hn => ⟨fend ⟨0, hn⟩ (Or.inl rfl),
      fend ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (Or.inr (by dsimp; omega))⟩, ?_⟩
    intro j hj
    let a : Fin n := ⟨j, by omega⟩
    let b : Fin n := ⟨j + 1, hj⟩
    change a ∈ C ∨ b ∈ C
    by_contra! hn
    apply not_isFloodingCascadeSet_of_disjoint_unstable (T := ({a,b} : Set (Fin n)))
      ⟨a, by simp⟩ ?_ ?_ hC
    · refine Set.disjoint_left.mpr (fun x hxc hx => ?_)
      rcases hx with rfl | rfl
      · exact hn.1 hxc
      · exact hn.2 hxc
    · intro x hx u hu v hv
      have hua : u ≠ a := fun he => hu.2 (by simp [he])
      have hub : u ≠ b := fun he => hu.2 (by simp [he])
      have hva : v ≠ a := fun he => hv.2 (by simp [he])
      have hvb : v ≠ b := fun he => hv.2 (by simp [he])
      rw [← Fin.val_ne_iff] at hua hub hva hvb
      have hu' := pathGraph_adj.mp hu.1
      have hv' := pathGraph_adj.mp hv.1
      apply Fin.ext
      rcases hx with rfl | rfl <;> dsimp [a,b] at * <;> omega
  · intro hC
    rw [← isFloodingCascadeSet_cascadeStep_iff]
    suffices hstep : cascadeStep (pathGraph n) C = Set.univ by
      rw [hstep]; exact isFloodingCascadeSet_univ _
    ext x; simp only [Set.mem_univ, iff_true, mem_cascadeStep]
    by_cases hx : x ∈ C
    · exact Or.inl hx
    · right
      have hn : 1 ≤ n := by have := x.isLt; omega
      obtain ⟨h0, hn1⟩ := hC.1 hn
      have hx0 : (x : ℕ) ≠ 0 := fun h ↦ hx ((Fin.ext h : x = ⟨0, hn⟩) ▸ h0)
      have hxn : (x : ℕ) ≠ n - 1 :=
        fun h ↦ hx ((Fin.ext h : x = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ▸ hn1)
      have hxlt : (x : ℕ) + 1 < n := by have := x.isLt; omega
      let u : Fin n := ⟨(x : ℕ) - 1, by omega⟩
      let w : Fin n := ⟨(x : ℕ) + 1, hxlt⟩
      have hu : u ∈ C := (hC.2 ((x : ℕ) - 1) (by omega)).resolve_right fun h ↦
        hx ((Fin.ext (by dsimp; omega) : (⟨(x : ℕ) - 1 + 1, by omega⟩ : Fin n) = x) ▸ h)
      refine ⟨u, hu, w, (hC.2 x hxlt).resolve_left hx, fun h ↦ ?_,
        pathGraph_adj.mpr (Or.inr (by dsimp [u]; omega)), pathGraph_adj.mpr (Or.inl rfl)⟩
      have hv := congrArg Fin.val h; dsimp [u, w] at hv; omega
/-- The flood polynomial of `SimpleGraph.pathGraph 1` is $x$. -/
theorem floodPolynomial_pathGraph_one :
    floodPolynomial (pathGraph 1) = Polynomial.X :=
  floodPolynomial_of_unique (pathGraph 1)

/-- The flood polynomial of `SimpleGraph.pathGraph 2` is $x^2$. -/
@[simp] theorem floodPolynomial_pathGraph_two :
    floodPolynomial (pathGraph 2) = Polynomial.X ^ 2 := by
  have hfin : floodFinsets (pathGraph 2) = {Finset.univ} := by
    ext C; simp only [mem_floodFinsets, isFloodingCascadeSet_pathGraph_iff, Finset.mem_singleton]
    refine ⟨fun h ↦ Finset.eq_univ_iff_forall.mpr fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨h0, h1⟩ := h.1 (by omega)
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> assumption
    · subst h; exact ⟨fun _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        fun _ _ ↦ Or.inl (Finset.mem_univ _)⟩
  rw [floodPolynomial_def, hfin, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin]

private def gluePathLast {k m : ℕ} (hkm : k < m) (D : Finset (Fin k)) : Finset (Fin m) :=
  insert ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩ (D.map (Fin.castLEEmb hkm.le))

private lemma card_gluePathLast {k m : ℕ} (hkm : k < m) (D : Finset (Fin k)) :
    (gluePathLast hkm D).card = D.card + 1 := by
  have hnot : ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ∉ D.map (Fin.castLEEmb hkm.le) := by
    simp only [Finset.mem_map, Fin.castLEEmb_apply, not_exists, not_and]
    intro y _ hy; have hv := congrArg Fin.val hy; dsimp at hv; have := y.isLt; omega
  rw [gluePathLast, Finset.card_insert_of_notMem hnot, Finset.card_map]

private lemma mem_gluePathLast_lt {k m : ℕ} (hkm : k < m) {D : Finset (Fin k)} {i : ℕ}
    (hi : i < k) : (⟨i, by omega⟩ : Fin m) ∈ gluePathLast hkm D ↔ (⟨i, hi⟩ : Fin k) ∈ D := by
  rw [gluePathLast, Finset.mem_insert, Finset.mem_map]
  refine ⟨?_, fun h ↦ Or.inr ⟨⟨i, hi⟩, h, rfl⟩⟩
  rintro (hlast | ⟨y, hy, heq⟩)
  · have hv := congrArg Fin.val hlast; dsimp at hv; omega
  · exact (Fin.ext (by simpa using congrArg Fin.val heq) : y = ⟨i, hi⟩) ▸ hy

private lemma gluePathLast_injective {k m : ℕ} (hkm : k < m) :
    Function.Injective (gluePathLast hkm) := fun D₁ D₂ heq ↦ by
  ext ⟨i, hi⟩; rw [← mem_gluePathLast_lt hkm hi, heq, mem_gluePathLast_lt hkm hi]

/-- Second-order linear recurrence for the flood polynomial of `SimpleGraph.pathGraph`:
for all `n ≥ 1`, $F_{P_{n + 2}}(x) = x F_{P_{n + 1}}(x) + x F_{P_n}(x)$. -/
theorem floodPolynomial_pathGraph_add_two {n : ℕ} (hn : 1 ≤ n) :
    floodPolynomial (pathGraph (n + 2)) =
      Polynomial.X * floodPolynomial (pathGraph (n + 1)) +
        Polynomial.X * floodPolynomial (pathGraph n) := by
  classical
  let vPrev : Fin (n + 2) := ⟨n, by omega⟩
  let F := floodFinsets (pathGraph (n + 2))
  let F₁ := F.filter fun C : Finset (Fin (n + 2)) ↦ vPrev ∈ C
  let F₂ := F.filter fun C : Finset (Fin (n + 2)) ↦ vPrev ∉ C
  have hlt1 : n + 1 < n + 2 := by omega
  have hlt2 : n < n + 2 := by omega
  have himg1 : F₁ = (floodFinsets (pathGraph (n + 1))).image (gluePathLast hlt1) := by
    ext C; simp only [F₁, F, Finset.mem_filter, Finset.mem_image, mem_floodFinsets,
      isFloodingCascadeSet_pathGraph_iff, hasPathFloodProperty_iff, Finset.mem_coe]
    constructor
    · rintro ⟨⟨hb, hcon⟩, hprev⟩
      refine ⟨Finset.univ.filter fun x : Fin (n + 1) ↦
          (⟨x, by have := x.isLt; omega⟩ : Fin (n + 2)) ∈ C,
        ⟨fun _ ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hb (by omega)).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩⟩,
          fun i hi ↦ by simpa using hcon i (by omega)⟩, ?_⟩
      ext ⟨i, hi⟩
      by_cases hil : i = n + 1
      · subst hil; have hlast : (⟨n + 1, hi⟩ : Fin (n + 2)) ∈ C := (hb (by omega)).2
        simp [gluePathLast, hlast]
      · rw [mem_gluePathLast_lt hlt1 (by omega)]; simp
    · rintro ⟨D, ⟨hb, hcon⟩, rfl⟩
      obtain ⟨h0, hn0⟩ := hb (by omega)
      refine ⟨⟨fun _ ↦ ⟨(mem_gluePathLast_lt hlt1 (by omega)).mpr h0, Finset.mem_insert_self _ _⟩,
          fun i hi ↦ ?_⟩, (mem_gluePathLast_lt hlt1 (by omega)).mpr hn0⟩
      by_cases hi1 : i + 1 < n + 1
      · exact (hcon i hi1).imp (mem_gluePathLast_lt hlt1 (by omega)).mpr
          (mem_gluePathLast_lt hlt1 hi1).mpr
      · have heq : (⟨i + 1, hi⟩ : Fin (n + 2)) = ⟨n + 1, hlt1⟩ := Fin.ext (by dsimp; omega)
        exact Or.inr (heq ▸ Finset.mem_insert_self _ _)
  have himg2 : F₂ = (floodFinsets (pathGraph n)).image (gluePathLast hlt2) := by
    ext C; simp only [F₂, F, Finset.mem_filter, Finset.mem_image, mem_floodFinsets,
      isFloodingCascadeSet_pathGraph_iff, hasPathFloodProperty_iff, Finset.mem_coe]
    constructor
    · rintro ⟨⟨hb, hcon⟩, hnprev⟩
      have hn1 : (⟨n - 1, by omega⟩ : Fin (n + 2)) ∈ C :=
        (hcon (n - 1) (by omega)).resolve_right fun h ↦
          hnprev ((Fin.ext (by dsimp [vPrev]; omega) : ⟨n - 1 + 1, _⟩ = vPrev) ▸ h)
      refine ⟨Finset.univ.filter fun x : Fin n ↦
          (⟨x, by have := x.isLt; omega⟩ : Fin (n + 2)) ∈ C,
        ⟨fun _ ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hb (by omega)).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn1⟩⟩,
          fun i hi ↦ by simpa using hcon i (by omega)⟩, ?_⟩
      ext ⟨i, hi⟩
      by_cases hil : i = n + 1
      · subst hil; have hlast : (⟨n + 1, hi⟩ : Fin (n + 2)) ∈ C := (hb (by omega)).2
        simp [gluePathLast, hlast]
      · by_cases hip : i = n
        · subst hip
          simp only [gluePathLast, Finset.mem_insert, Finset.mem_map, Fin.castLEEmb_apply]
          refine ⟨?_, fun hc ↦ (hnprev hc).elim⟩
          rintro (hlast | ⟨y, _, hy⟩)
          · have hv := congrArg Fin.val hlast; dsimp at hv; omega
          · have hv := congrArg Fin.val hy; dsimp at hv; have := y.isLt; omega
        · rw [mem_gluePathLast_lt hlt2 (by omega)]; simp
    · rintro ⟨D, ⟨hb, hcon⟩, rfl⟩
      obtain ⟨h0, hn1⟩ := hb hn
      refine ⟨⟨fun _ ↦ ⟨(mem_gluePathLast_lt hlt2 hn).mpr h0, Finset.mem_insert_self _ _⟩,
          fun i hi ↦ ?_⟩, ?_⟩
      · by_cases hi1 : i + 1 < n
        · exact (hcon i hi1).imp (mem_gluePathLast_lt hlt2 (by omega)).mpr
            (mem_gluePathLast_lt hlt2 hi1).mpr
        · by_cases hi2 : i + 1 = n
          · have heq : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (n + 2)) = ⟨n - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            exact Or.inl (heq ▸ (mem_gluePathLast_lt hlt2 (by omega)).mpr hn1)
          · have heq : (⟨i + 1, hi⟩ : Fin (n + 2)) = ⟨n + 1, hlt1⟩ := Fin.ext (by dsimp; omega)
            exact Or.inr (heq ▸ Finset.mem_insert_self _ _)
      · simp only [gluePathLast, Finset.mem_insert, Finset.mem_map, Fin.castLEEmb_apply, not_or]
        refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [vPrev] at hv; omega, ?_⟩
        rintro ⟨y, _, hy⟩; have hv := congrArg Fin.val hy; dsimp [vPrev] at hv
        have := y.isLt; omega
  have hsum1 : ∑ C ∈ F₁, (Polynomial.X : Polynomial ℤ) ^ C.card =
      Polynomial.X * floodPolynomial (pathGraph (n + 1)) := by
    rw [himg1, Finset.sum_image fun _ _ _ _ h ↦ gluePathLast_injective hlt1 h,
      floodPolynomial_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ ↦ by rw [card_gluePathLast, pow_succ']
  have hsum2 : ∑ C ∈ F₂, (Polynomial.X : Polynomial ℤ) ^ C.card =
      Polynomial.X * floodPolynomial (pathGraph n) := by
    rw [himg2, Finset.sum_image fun _ _ _ _ h ↦ gluePathLast_injective hlt2 h,
      floodPolynomial_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ ↦ by rw [card_gluePathLast, pow_succ']
  rw [floodPolynomial_def,
    ← Finset.sum_filter_add_sum_filter_not F (fun C : Finset (Fin (n + 2)) ↦ vPrev ∈ C)]
  exact congrArg₂ (· + ·) hsum1 hsum2

/-- Subtraction-indexed recurrence $F_{P_n}(x) = x F_{P_{n - 1}}(x) + x F_{P_{n - 2}}(x)$ for
`3 ≤ n`. -/
theorem floodPolynomial_pathGraph_rec {n : ℕ} (hn : 3 ≤ n) :
    floodPolynomial (pathGraph n) =
      Polynomial.X * floodPolynomial (pathGraph (n - 1)) +
        Polynomial.X * floodPolynomial (pathGraph (n - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact floodPolynomial_pathGraph_add_two (n := k + 1) (by omega)

end Papers.arxiv_2504_04233
