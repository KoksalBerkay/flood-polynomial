import FloodPolynomial.Source.Cascade
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Circulant

/- Adapted from Google DeepMind, formal-papers-2025, arxiv/2504.04233.
   The Lean source is distributed under Apache-2.0. The source paper is
   Saoub, Weselcouch, Wilhoit, and Wills, arXiv:2504.04233 (CC BY 4.0).
   Imports and selected proofs were adapted for Lean 4.31.
-/

namespace Papers.arxiv_2504_04233

open SimpleGraph

section FloodFinsets

variable {V W : Type*}

/-- The finset $\mathcal{F}(G)$ of all flooding cascade finsets of a finite graph `G`. -/
noncomputable def floodFinsets [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun C : Finset V ↦ IsFloodingCascadeSet G (C : Set V)

@[simp, grind =] lemma mem_floodFinsets [Fintype V] {G : SimpleGraph V} {C : Finset V} :
    C ∈ floodFinsets G ↔ IsFloodingCascadeSet G (C : Set V) := by classical simp [floodFinsets]

lemma univ_mem_floodFinsets [Fintype V] (G : SimpleGraph V) :
    Finset.univ ∈ floodFinsets G := by simp

lemma floodFinsets_nonempty [Fintype V] (G : SimpleGraph V) : (floodFinsets G).Nonempty :=
  ⟨Finset.univ, univ_mem_floodFinsets G⟩

lemma floodFinsets_eq_filter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    floodFinsets G = Finset.univ.filter
      fun C : Finset V ↦ cascadeFinsetSeq G C (Fintype.card V) = Finset.univ := by
  ext C; rw [mem_floodFinsets, isFloodingCascadeSet_coe_iff_cascadeFinsetSeq, Finset.mem_filter]
  simp

/-- Any superset of a flooding finset belongs to `floodFinsets G`. -/
theorem superset_mem_floodFinsets [Fintype V] {G : SimpleGraph V} {C C' : Finset V}
    (hC : C ∈ floodFinsets G) (hsub : C ⊆ C') : C' ∈ floodFinsets G :=
  mem_floodFinsets.mpr (isFloodingCascadeSet_mono (mem_floodFinsets.mp hC)
    (Finset.coe_subset.mpr hsub))

/-- A one-element finset `C` belongs to `floodFinsets G` iff `Fintype.card V = 1`. -/
theorem mem_floodFinsets_iff_card_eq_one_of_card_eq_one [Fintype V] (G : SimpleGraph V)
    {C : Finset V} (hC : C.card = 1) : C ∈ floodFinsets G ↔ Fintype.card V = 1 := by
  rw [mem_floodFinsets,
    isFloodingCascadeSet_iff_natCard_eq_one_of_ncard_eq_one G (by simpa [Set.ncard_coe_finset]),
    Nat.card_eq_fintype_card]

/-- Graph isomorphism induces a bijection on `floodFinsets`. -/
@[simps!]
noncomputable def iso_floodFinsetsEquiv [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : floodFinsets G ≃ floodFinsets H where
  toFun C := ⟨C.1.map e.toEquiv.toEmbedding, by
    simpa [Finset.coe_map] using (iso_isFloodingCascadeSet_image_iff e (C.1 : Set V)).mpr
      (mem_floodFinsets.mp C.2)⟩
  invFun D := ⟨D.1.map e.symm.toEquiv.toEmbedding, by
    simpa [Finset.coe_map] using (iso_isFloodingCascadeSet_image_iff e.symm (D.1 : Set W)).mpr
      (mem_floodFinsets.mp D.2)⟩
  left_inv C := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext x; simp
  right_inv D := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext y; simp

lemma card_iso_floodFinsetsEquiv_apply [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (C : floodFinsets G) :
    (iso_floodFinsetsEquiv e C : Finset W).card = (C : Finset V).card := by
  simp [iso_floodFinsetsEquiv]

/-- The finset of all minimal flooding cascade finsets of a finite graph `G`. -/
noncomputable def minimalFloodFinsets [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun C : Finset V ↦ IsMinimalFloodingCascadeSet G (C : Set V)

@[simp, grind =] lemma mem_minimalFloodFinsets [Fintype V] {G : SimpleGraph V} {C : Finset V} :
    C ∈ minimalFloodFinsets G ↔ IsMinimalFloodingCascadeSet G (C : Set V) := by
  classical simp [minimalFloodFinsets]

lemma minimalFloodFinsets_subset_floodFinsets [Fintype V] (G : SimpleGraph V) :
    minimalFloodFinsets G ⊆ floodFinsets G :=
  fun _ hC ↦ mem_floodFinsets.mpr (mem_minimalFloodFinsets.mp hC).1

lemma mem_minimalFloodFinsets_iff_floodFinsets [Fintype V] {G : SimpleGraph V} {C : Finset V} :
    C ∈ minimalFloodFinsets G ↔ C ∈ floodFinsets G ∧ ∀ K ∈ floodFinsets G, K ⊆ C → K = C := by
  classical
  rw [mem_minimalFloodFinsets, isMinimalFloodingCascadeSet_iff, mem_floodFinsets]
  refine and_congr_right fun _ ↦ ⟨fun h K hK hKC ↦
      Finset.coe_injective (h K (mem_floodFinsets.mp hK) (Finset.coe_subset.mpr hKC)),
    fun h K hK hKC ↦ ?_⟩
  have hKf := h K.toFinset (mem_floodFinsets.mpr (by simpa using hK))
    fun _ hx ↦ hKC (Set.mem_toFinset.mp hx)
  simpa using congrArg (fun S : Finset V ↦ (S : Set V)) hKf

/-- Every flooding cascade finset of a finite graph contains a minimal flooding cascade finset. -/
theorem exists_mem_minimalFloodFinsets_subset [Fintype V] {G : SimpleGraph V} {C : Finset V}
    (hC : C ∈ floodFinsets G) : ∃ M ∈ minimalFloodFinsets G, M ⊆ C := by
  classical
  obtain ⟨M, hMC, hM⟩ := exists_isMinimalFloodingCascadeSet_subset (mem_floodFinsets.mp hC)
  exact ⟨M.toFinset, mem_minimalFloodFinsets.mpr (by simpa using hM),
    fun _ hx ↦ hMC (Set.mem_toFinset.mp hx)⟩

/-- Graph isomorphism induces a bijection on `minimalFloodFinsets`. -/
@[simps!]
noncomputable def iso_minimalFloodFinsetsEquiv [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : minimalFloodFinsets G ≃ minimalFloodFinsets H where
  toFun C := ⟨C.1.map e.toEquiv.toEmbedding, by
    simpa [Finset.coe_map] using (iso_isMinimalFloodingCascadeSet_image_iff e (C.1 : Set V)).mpr
      (mem_minimalFloodFinsets.mp C.2)⟩
  invFun D := ⟨D.1.map e.symm.toEquiv.toEmbedding, by
    simpa [Finset.coe_map] using
      (iso_isMinimalFloodingCascadeSet_image_iff e.symm (D.1 : Set W)).mpr
        (mem_minimalFloodFinsets.mp D.2)⟩
  left_inv C := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext x; simp
  right_inv D := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext y; simp

end FloodFinsets

section FloodPolynomial

variable {V W : Type*}

/-- The number $c_k$ of $k$-element flooding cascade finsets of a finite graph `G`. -/
noncomputable def floodCount [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ((floodFinsets G).filter fun C ↦ C.card = k).card

lemma floodCount_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    floodCount G k = ((floodFinsets G).filter fun C ↦ C.card = k).card := rfl

/-- The number of $k$-element flooding cascade sets of `G` is at most $\binom{|V|}{k}$. -/
theorem floodCount_le_choose [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    floodCount G k ≤ (Fintype.card V).choose k := by
  classical
  rw [floodCount_def, ← Finset.card_univ, ← Finset.card_powersetCard]
  exact Finset.card_le_card fun C hC ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ C, (Finset.mem_filter.mp hC).2⟩

lemma floodCount_eq_zero_of_card_lt [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < k) : floodCount G k = 0 :=
  Nat.eq_zero_of_le_zero ((floodCount_le_choose G k).trans_eq (Nat.choose_eq_zero_of_lt hk))

@[simp] theorem floodCount_card_univ [Fintype V] (G : SimpleGraph V) :
    floodCount G (Fintype.card V) = 1 := by
  rw [floodCount_def, Finset.card_eq_one]; refine ⟨Finset.univ, Finset.ext fun C ↦ ?_⟩
  simp only [Finset.mem_filter, mem_floodFinsets, Finset.mem_singleton, Finset.card_eq_iff_eq_univ]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [h], h⟩⟩

lemma floodCount_zero_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    floodCount G 0 = 0 := by
  rw [floodCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro C hC hcard
  rw [Finset.card_eq_zero.mp hcard, mem_floodFinsets, Finset.coe_empty,
    isFloodingCascadeSet_empty_iff] at hC
  exact not_isEmpty_of_nonempty V hC

@[simp] lemma floodCount_zero_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    floodCount G 0 = 1 := by simpa [Fintype.card_eq_zero] using floodCount_card_univ G

/-- If `1 < Fintype.card V`, no singleton floods `G`, so `floodCount G 1 = 0`. -/
theorem floodCount_one_eq_zero_of_one_lt_card [Fintype V] (G : SimpleGraph V)
    (h : 1 < Fintype.card V) : floodCount G 1 = 0 := by
  rw [floodCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro C hC hcard
  have := (mem_floodFinsets_iff_card_eq_one_of_card_eq_one G hcard).mp hC; omega

/-- The flood polynomial $F_G(x) = \sum_{C \in \mathcal{F}(G)} x^{|C|} \in \mathbb{Z}[x]$ of `G`. -/
noncomputable def floodPolynomial [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  ∑ C ∈ floodFinsets G, Polynomial.X ^ C.card

lemma floodPolynomial_def [Fintype V] (G : SimpleGraph V) :
    floodPolynomial G = ∑ C ∈ floodFinsets G, Polynomial.X ^ C.card := rfl

/-- Coefficient expansion $F_G(x) = \sum_{k = 0}^{|V|} c_k x^k$ of `floodPolynomial G`. -/
theorem floodPolynomial_eq_sum_range [Fintype V] (G : SimpleGraph V) :
    floodPolynomial G = ∑ k ∈ Finset.range (Fintype.card V + 1),
      Polynomial.C (floodCount G k : ℤ) * Polynomial.X ^ k := by
  classical
  have hmaps : Set.MapsTo (Finset.card : Finset V → ℕ) ↑(floodFinsets G)
      ↑(Finset.range (Fintype.card V + 1)) :=
    fun C _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le C.card_le_univ))
  rw [floodPolynomial_def, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun C hC ↦ by rw [(Finset.mem_filter.mp hC).2],
    Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_eq_natCast, floodCount_def]

@[simp] theorem coeff_floodPolynomial [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (floodPolynomial G).coeff k = (floodCount G k : ℤ) := by
  rw [floodPolynomial_eq_sum_range, Polynomial.finsetSum_coeff]
  by_cases hk : k < Fintype.card V + 1
  · simp [Finset.mem_range.mpr hk]
  · rw [floodCount_eq_zero_of_card_lt G (by omega), Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
    exact fun hkj ↦ absurd (hkj ▸ Finset.mem_range.mp hj) (by omega)

/-- Every coefficient of `floodPolynomial G` is nonnegative. -/
theorem coeff_floodPolynomial_nonneg [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    0 ≤ (floodPolynomial G).coeff k := by rw [coeff_floodPolynomial]; exact Nat.cast_nonneg _

/-- The degree-`k` coefficient of `floodPolynomial G` is bounded above by $\binom{|V|}{k}$. -/
theorem coeff_floodPolynomial_le_choose [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (floodPolynomial G).coeff k ≤ ((Fintype.card V).choose k : ℤ) := by
  rw [coeff_floodPolynomial]; exact Nat.cast_le.mpr (floodCount_le_choose G k)

/-- Combined binomial bounds $0 \le c_k \le \binom{|V|}{k}$ on `(floodPolynomial G).coeff k`. -/
theorem coeff_floodPolynomial_bounds [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    0 ≤ (floodPolynomial G).coeff k ∧
      (floodPolynomial G).coeff k ≤ ((Fintype.card V).choose k : ℤ) :=
  ⟨coeff_floodPolynomial_nonneg G k, coeff_floodPolynomial_le_choose G k⟩

/-- The flood polynomial of a finite graph is never zero. -/
theorem floodPolynomial_ne_zero [Fintype V] (G : SimpleGraph V) : floodPolynomial G ≠ 0 := by
  intro h; have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff (Fintype.card V)) h; simp at hc

/-- The degree of `floodPolynomial G` equals `Fintype.card V`. -/
@[simp] theorem natDegree_floodPolynomial [Fintype V] (G : SimpleGraph V) :
    (floodPolynomial G).natDegree = Fintype.card V :=
  le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
      rw [coeff_floodPolynomial, floodCount_eq_zero_of_card_lt G hN, Nat.cast_zero])
    (Polynomial.le_natDegree_of_ne_zero (by simp))

/-- The flood polynomial of any finite graph is monic. -/
theorem monic_floodPolynomial [Fintype V] (G : SimpleGraph V) : (floodPolynomial G).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_floodPolynomial, coeff_floodPolynomial,
    floodCount_card_univ, Nat.cast_one]

/-- Evaluating `floodPolynomial G` at `1` counts all flooding cascade finsets of `G`. -/
theorem eval_one_floodPolynomial [Fintype V] (G : SimpleGraph V) :
    (floodPolynomial G).eval 1 = ((floodFinsets G).card : ℤ) := by
  rw [floodPolynomial_def, Polynomial.eval_finsetSum]; simp

@[simp] lemma floodPolynomial_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    floodPolynomial G = 1 := by simp [floodPolynomial_eq_sum_range, Fintype.card_eq_zero]

@[simp] lemma floodPolynomial_of_unique [Fintype V] [Unique V] (G : SimpleGraph V) :
    floodPolynomial G = Polynomial.X := by
  have hc0 : floodCount G 0 = 0 := floodCount_zero_of_nonempty G
  have hc1 : floodCount G 1 = 1 := by simpa [Fintype.card_unique] using floodCount_card_univ G
  rw [floodPolynomial_eq_sum_range, Fintype.card_unique, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [hc0, hc1]

/-- The flood polynomial of an edgeless graph on `V` is $x^{|V|}$. -/
@[simp] theorem floodPolynomial_bot [Fintype V] :
    floodPolynomial (⊥ : SimpleGraph V) = Polynomial.X ^ Fintype.card V := by
  have hbot : floodFinsets (⊥ : SimpleGraph V) = {Finset.univ} := by
    ext; simp [Finset.coe_eq_univ]
  rw [floodPolynomial_def, hbot, Finset.sum_singleton, Finset.card_univ]

/-- Any cardinality-preserving bijection between `floodFinsets G` and `floodFinsets H` implies
`floodPolynomial G = floodPolynomial H`. -/
theorem floodPolynomial_eq_of_sizePreservingEquiv [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : floodFinsets G ≃ floodFinsets H)
    (hcard : ∀ C : floodFinsets G, (f C : Finset W).card = (C : Finset V).card) :
    floodPolynomial G = floodPolynomial H := by
  rw [floodPolynomial_def, floodPolynomial_def, ← Finset.sum_coe_sort (floodFinsets G),
    ← Finset.sum_coe_sort (floodFinsets H)]
  exact Fintype.sum_equiv f _ _ fun C ↦ by rw [hcard C]

/-- Graphs on `V` with equal `floodFinsets` have equal flood polynomials. -/
theorem floodPolynomial_eq_of_floodFinsets_eq [Fintype V] {G H : SimpleGraph V}
    (h : floodFinsets G = floodFinsets H) : floodPolynomial G = floodPolynomial H := by
  rw [floodPolynomial_def, floodPolynomial_def, h]

/-- Isomorphic finite graphs have equal flood polynomials. -/
theorem iso_floodPolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : floodPolynomial G = floodPolynomial H :=
  floodPolynomial_eq_of_sizePreservingEquiv (iso_floodFinsetsEquiv e)
    (card_iso_floodFinsetsEquiv_apply e)

/-- Graph isomorphism preserves `floodCount` at every cardinality `k`. -/
theorem iso_floodCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : floodCount G k = floodCount H k :=
  Int.ofNat.inj <| by
    simpa using congrArg (fun p : Polynomial ℤ ↦ p.coeff k) (iso_floodPolynomial_eq e)

end FloodPolynomial

section DisjointUnion

variable {V W : Type*}

private lemma preimage_inl_cascadeSeq (H : SimpleGraph V) (K : SimpleGraph W) (C : Set (V ⊕ W))
    (m : ℕ) : Sum.inl ⁻¹' cascadeSeq (H ⊕g K) C m = cascadeSeq H (Sum.inl ⁻¹' C) m := by
  induction m with
  | zero => rfl
  | succ _ ih =>
    rw [cascadeSeq_succ, cascadeSeq_succ, ← ih]; ext u
    simp only [Set.mem_preimage, mem_cascadeStep]; refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨v₁ | _, hv₁, v₂ | _, hv₂, hne, hadj₁, hadj₂⟩
      · exact ⟨v₁, hv₁, v₂, hv₂, fun h ↦ hne (congrArg Sum.inl h),
          hadj₁, hadj₂⟩
      · simp at hadj₂
      · simp at hadj₁
      · simp at hadj₁
    · rintro ⟨v₁, hv₁, v₂, hv₂, hne, hadj₁, hadj₂⟩
      exact ⟨.inl v₁, hv₁, .inl v₂, hv₂, fun h ↦ hne (Sum.inl.inj h),
        hadj₁, hadj₂⟩

private lemma preimage_inr_cascadeSeq (H : SimpleGraph V) (K : SimpleGraph W) (C : Set (V ⊕ W))
    (m : ℕ) : Sum.inr ⁻¹' cascadeSeq (H ⊕g K) C m = cascadeSeq K (Sum.inr ⁻¹' C) m := by
  induction m with
  | zero => rfl
  | succ _ ih =>
    rw [cascadeSeq_succ, cascadeSeq_succ, ← ih]; ext w
    simp only [Set.mem_preimage, mem_cascadeStep]; refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨_ | w₁, hw₁, _ | w₂, hw₂, hne, hadj₁, hadj₂⟩
      · simp at hadj₁
      · simp at hadj₁
      · simp at hadj₂
      · exact ⟨w₁, hw₁, w₂, hw₂, fun h ↦ hne (congrArg Sum.inr h),
          hadj₁, hadj₂⟩
    · rintro ⟨w₁, hw₁, w₂, hw₂, hne, hadj₁, hadj₂⟩
      exact ⟨.inr w₁, hw₁, .inr w₂, hw₂, fun h ↦ hne (Sum.inr.inj h),
        hadj₁, hadj₂⟩

/-- A vertex set `C` floods `H ⊕g K` iff its left and right preimages flood `H` and `K`. -/
@[simp] theorem isFloodingCascadeSet_sum_iff (H : SimpleGraph V) (K : SimpleGraph W)
    (C : Set (V ⊕ W)) :
    IsFloodingCascadeSet (H ⊕g K) C ↔
      IsFloodingCascadeSet H (Sum.inl ⁻¹' C) ∧ IsFloodingCascadeSet K (Sum.inr ⁻¹' C) := by
  have hinl : Sum.inl ⁻¹' cascadeClosure (H ⊕g K) C = cascadeClosure H (Sum.inl ⁻¹' C) := by
    rw [cascadeClosure_def, cascadeClosure_def, Set.preimage_iUnion]
    simp_rw [preimage_inl_cascadeSeq]
  have hinr : Sum.inr ⁻¹' cascadeClosure (H ⊕g K) C = cascadeClosure K (Sum.inr ⁻¹' C) := by
    rw [cascadeClosure_def, cascadeClosure_def, Set.preimage_iUnion]
    simp_rw [preimage_inr_cascadeSeq]
  rw [isFloodingCascadeSet_iff, isFloodingCascadeSet_iff, isFloodingCascadeSet_iff, ← hinl, ← hinr]
  simp only [Set.eq_univ_iff_forall, Set.mem_preimage]
  exact ⟨fun h ↦ ⟨fun v ↦ h (.inl v), fun w ↦ h (.inr w)⟩, fun ⟨hH, hK⟩ x ↦ Sum.casesOn x hH hK⟩

/-- Flooding finsets of `H ⊕g K` correspond bijectively to `floodFinsets H × floodFinsets K`. -/
@[simps!]
noncomputable def floodFinsetsSumEquiv [Fintype V] [Fintype W] (H : SimpleGraph V)
    (K : SimpleGraph W) : floodFinsets (H ⊕g K) ≃ floodFinsets H × floodFinsets K where
  toFun C :=
    (⟨C.1.toLeft, mem_floodFinsets.mpr <| by
        convert ((isFloodingCascadeSet_sum_iff H K (C.1 : Set (V ⊕ W))).mp
          (mem_floodFinsets.mp C.2)).1 using 1; ext; simp⟩,
     ⟨C.1.toRight, mem_floodFinsets.mpr <| by
        convert ((isFloodingCascadeSet_sum_iff H K (C.1 : Set (V ⊕ W))).mp
          (mem_floodFinsets.mp C.2)).2 using 1; ext; simp⟩)
  invFun p :=
    ⟨p.1.1.disjSum p.2.1, mem_floodFinsets.mpr <| (isFloodingCascadeSet_sum_iff H K _).mpr
      ⟨by convert mem_floodFinsets.mp p.1.2 using 1; ext; simp,
       by convert mem_floodFinsets.mp p.2.2 using 1; ext; simp⟩⟩
  left_inv C := Subtype.ext Finset.toLeft_disjSum_toRight
  right_inv p := Prod.ext (Subtype.ext Finset.toLeft_disjSum) (Subtype.ext Finset.toRight_disjSum)

/-- Multiplicativity of the flood polynomial across disjoint unions. -/
@[simp] theorem floodPolynomial_sum [Fintype V] [Fintype W] (H : SimpleGraph V)
    (K : SimpleGraph W) : floodPolynomial (H ⊕g K) = floodPolynomial H * floodPolynomial K := by
  rw [floodPolynomial_def, floodPolynomial_def, floodPolynomial_def,
    ← Finset.sum_coe_sort (floodFinsets (H ⊕g K)), ← Finset.sum_coe_sort (floodFinsets H),
    ← Finset.sum_coe_sort (floodFinsets K), Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (floodFinsetsSumEquiv H K) _ _ fun C ↦ by
    simp [← pow_add, Finset.card_toLeft_add_card_toRight]

end DisjointUnion
end Papers.arxiv_2504_04233
