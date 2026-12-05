import FloodPolynomial.Source.Polynomial
import Mathlib.Tactic.Linarith

/- Adapted from Google DeepMind, formal-papers-2025, arxiv/2504.04233.
   The Lean source is distributed under Apache-2.0. The source paper is
   Saoub, Weselcouch, Wilhoit, and Wills, arXiv:2504.04233 (CC BY 4.0).
   Imports and selected proofs were adapted for Lean 4.31.
-/

namespace Papers.arxiv_2504_04233

open SimpleGraph

variable {V W : Type*}

private lemma cascadeStep_eq_univ_floods {G : SimpleGraph V} {C : Set V}
    (h : cascadeStep G C = Set.univ) : IsFloodingCascadeSet G C := by
  rw [← isFloodingCascadeSet_cascadeStep_iff, h]; exact isFloodingCascadeSet_univ G

/-- The number of vertices of `G` equals the degree of `floodPolynomial G`. -/
theorem card_eq_natDegree_floodPolynomial [Fintype V] (G : SimpleGraph V) :
    Fintype.card V = (floodPolynomial G).natDegree := (natDegree_floodPolynomial G).symm

/-- Two finite graphs with equal flood polynomials have the same number of vertices. -/
theorem card_eq_of_floodPolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : floodPolynomial G = floodPolynomial H) :
    Fintype.card V = Fintype.card W := by
  rw [card_eq_natDegree_floodPolynomial G, h, card_eq_natDegree_floodPolynomial H]

private theorem nontrivial_of_not_subsingleton {T : Set V} (h : ¬ T.Subsingleton) :
    T.Nontrivial := by
  by_contra hn
  exact h (Set.not_nontrivial_iff.mp hn)

noncomputable def isolatedOrLeafFinset [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (G.neighborSet v).Subsingleton)

lemma isolatedOrLeafFinset_def [Fintype V] (G : SimpleGraph V) :
    isolatedOrLeafFinset G = (by
      classical
      exact Finset.univ.filter (fun v => (G.neighborSet v).Subsingleton)) := rfl

@[simp] lemma mem_isolatedOrLeafFinset [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ isolatedOrLeafFinset G ↔ (G.neighborSet v).Subsingleton := by
  classical
  simp [isolatedOrLeafFinset]

/-- The complement `{v}ᶜ` of a single vertex `v` floods `G` iff `v` is neither isolated nor a
leaf. -/
theorem isFloodingCascadeSet_compl_singleton_iff (G : SimpleGraph V) (v : V) :
    IsFloodingCascadeSet G ({v}ᶜ : Set V) ↔ ¬ ((G.neighborSet v).Subsingleton) := by
  refine ⟨fun hflood hv ↦ not_isFloodingCascadeSet_of_disjoint_unstable (Set.singleton_nonempty v)
      disjoint_compl_left (fun x hx ↦ ?_) hflood, fun hnv ↦ ?_⟩
  · obtain rfl := Set.mem_singleton_iff.mp hx
    exact hv.anti Set.sdiff_subset
  · obtain ⟨u, hvu, w, hvw, huw⟩ := nontrivial_of_not_subsingleton hnv
    refine cascadeStep_eq_univ_floods (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
    simp only [mem_cascadeStep, Set.mem_compl_iff, Set.mem_singleton_iff]
    by_cases hxv : x = v
    · subst hxv; exact Or.inr ⟨u, G.ne_of_adj hvu.symm, w, G.ne_of_adj hvw.symm, huw, hvu, hvw⟩
    · exact Or.inl hxv

/-- Corollary `\label{leaves in cascade set}` (Set form): every flooding cascade set contains
every isolated vertex and every leaf. -/
theorem isolatedOrLeaf_mem_of_isFloodingCascadeSet {G : SimpleGraph V} {C : Set V}
    (hC : IsFloodingCascadeSet G C) {v : V} (hv : (G.neighborSet v).Subsingleton) : v ∈ C := by
  by_contra hnv
  exact (isFloodingCascadeSet_compl_singleton_iff G v).mp
    (isFloodingCascadeSet_mono hC (Set.subset_compl_singleton_iff.mpr hnv)) hv

/-- Corollary `\label{leaves in cascade set}` (Finset form): `isolatedOrLeafFinset G ⊆ C` for
every `C ∈ floodFinsets G`. -/
theorem isolatedOrLeafFinset_subset_of_mem_floodFinsets [Fintype V] {G : SimpleGraph V}
    {C : Finset V} (hC : C ∈ floodFinsets G) : isolatedOrLeafFinset G ⊆ C := fun _ hv ↦
  Finset.mem_coe.mp (isolatedOrLeaf_mem_of_isFloodingCascadeSet (mem_floodFinsets.mp hC)
    (mem_isolatedOrLeafFinset.mp hv))

private lemma floodCount_card_sub_one_add_card_isolatedOrLeafFinset [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    floodCount G (Fintype.card V - 1) + (isolatedOrLeafFinset G).card = Fintype.card V := by
  classical
  let nonLeaf : Finset V := Finset.univ.filter fun v ↦ ¬ ((G.neighborSet v).Subsingleton)
  have hbij : nonLeaf.card = floodCount G (Fintype.card V - 1) := by
    rw [floodCount_def]
    refine Finset.card_bij (fun v _ ↦ ({v}ᶜ : Finset V)) (fun v hv ↦ ?_)
      (fun _ _ _ _ h ↦ Finset.singleton_injective (compl_inj_iff.mp h)) fun C hC ↦ ?_
    · refine Finset.mem_filter.mpr ⟨mem_floodFinsets.mpr ?_,
        by rw [Finset.card_compl, Finset.card_singleton]⟩
      rw [Finset.coe_compl, Finset.coe_singleton]
      exact (isFloodingCascadeSet_compl_singleton_iff G v).mpr (Finset.mem_filter.mp hv).2
    · have hc1 : Cᶜ.card = 1 := by
        have := (Finset.mem_filter.mp hC).2; have := Finset.card_compl C
        have := Fintype.card_pos (α := V); omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
      have hCv : (C : Set V) = ({v}ᶜ : Set V) := by
        rw [← compl_compl C, Finset.coe_compl, hv, Finset.coe_singleton]
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, (isFloodingCascadeSet_compl_singleton_iff
        G v).mp (hCv ▸ mem_floodFinsets.mp (Finset.mem_filter.mp hC).1)⟩,
        by rw [← compl_compl C, hv]⟩
  have hsum : (isolatedOrLeafFinset G).card + nonLeaf.card = Fintype.card V := by
    simpa [isolatedOrLeafFinset_def, nonLeaf] using
      (Finset.card_filter_add_card_filter_not (fun v ↦ (G.neighborSet v).Subsingleton)
        (s := Finset.univ)).trans Finset.card_univ
  omega

/-- Theorem `\label{numleaves}` (`ℕ` form): the total number of isolated vertices and leaves is
`|V| - c_{|V| - 1}`. -/
theorem card_isolatedOrLeafFinset_eq_sub_floodCount [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (isolatedOrLeafFinset G).card = Fintype.card V - floodCount G (Fintype.card V - 1) := by
  have h := floodCount_card_sub_one_add_card_isolatedOrLeafFinset G; omega

/-- Theorem `\label{numleaves}` (`ℤ` form): the total number of isolated vertices and leaves
equals $|V| - c_{|V| - 1}$, where $c_{|V| - 1}$ is the coefficient of $x^{|V| - 1}$ in $F_G(x)$. -/
theorem card_isolatedOrLeafFinset_eq_sub_coeff_floodPolynomial [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ((isolatedOrLeafFinset G).card : ℤ) =
      (Fintype.card V : ℤ) - (floodPolynomial G).coeff (Fintype.card V - 1) := by
  have h := floodCount_card_sub_one_add_card_isolatedOrLeafFinset G
  rw [coeff_floodPolynomial]; omega

/-- Definition `\label{deftrigger}`: a 2-element finset `S = {u, v}` is a **trigger** in `G` if
`u` and `v` are adjacent and both have degree `2`. -/
def IsTrigger {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop := by
  classical
  exact ∃ u v : V, u ≠ v ∧ S = {u, v} ∧ G.Adj u v ∧
    (G.neighborSet u).ncard = 2 ∧ (G.neighborSet v).ncard = 2
lemma isTrigger_def {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    IsTrigger G S = by
      classical
      exact ∃ u v : V, u ≠ v ∧ S = {u, v} ∧ G.Adj u v ∧
        (G.neighborSet u).ncard = 2 ∧ (G.neighborSet v).ncard = 2 := rfl

lemma isTrigger_iff [DecidableEq V] {G : SimpleGraph V} {S : Finset V} :
    IsTrigger G S ↔ ∃ u v : V, u ≠ v ∧ S = {u, v} ∧ G.Adj u v ∧
      (G.neighborSet u).ncard = 2 ∧ (G.neighborSet v).ncard = 2 := by
  simp only [isTrigger_def]
  exact exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ by simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton]

@[simp, grind =] theorem isTrigger_pair_iff [DecidableEq V] {G : SimpleGraph V} {u v : V} :
    IsTrigger G {u, v} ↔
      u ≠ v ∧ G.Adj u v ∧ (G.neighborSet u).ncard = 2 ∧ (G.neighborSet v).ncard = 2 := by
  rw [isTrigger_iff]
  refine ⟨?_, fun ⟨huv, hadj, hu, hv⟩ ↦ ⟨u, v, huv, rfl, hadj, hu, hv⟩⟩
  rintro ⟨a, b, hab, hset, hadj, ha, hb⟩
  have huv : u ≠ v := fun h ↦ by
    subst h; have hcard := congrArg Finset.card hset; simp [Finset.card_pair hab] at hcard
  have hmem : a ∈ ({u, v} : Finset V) ∧ b ∈ ({u, v} : Finset V) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with ⟨rfl | rfl, rfl | rfl⟩ <;> simp_all [hadj.symm]

lemma ncard_neighborSet {G : SimpleGraph V} (v : V) [Fintype (G.neighborSet v)] :
    (G.neighborSet v).ncard = G.degree v := Set.ncard_eq_toFinset_card' _

theorem isTrigger_iff_degree_eq_two [DecidableEq V] {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {S : Finset V} :
    IsTrigger G S ↔ ∃ u v : V, u ≠ v ∧ S = {u, v} ∧ G.Adj u v ∧
      G.degree u = 2 ∧ G.degree v = 2 := by
  rw [isTrigger_iff]; simp_rw [← ncard_neighborSet]

theorem isTrigger_pair_iff_degree_eq_two [DecidableEq V] {G : SimpleGraph V} {u v : V}
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)] :
    IsTrigger G {u, v} ↔ u ≠ v ∧ G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2 := by
  rw [isTrigger_pair_iff, ← ncard_neighborSet, ← ncard_neighborSet]

/-- Graph isomorphisms preserve and reflect triggers. -/
theorem Iso.isTrigger_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    IsTrigger G S ↔ IsTrigger H (S.map e.toEquiv.toEmbedding) := by
  classical
  have himg : ∀ v : V, (H.neighborSet (e v)).ncard = (G.neighborSet v).ncard := fun v ↦ by
    rw [← show e '' G.neighborSet v = H.neighborSet (e v) from by
        ext w; simp only [Set.mem_image, mem_neighborSet]
        exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ e.map_adj_iff.mpr ha,
          fun hw ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩,
      Set.ncard_image_of_injective _ e.injective]
  rw [Papers.arxiv_2504_04233.isTrigger_iff (G := G), Papers.arxiv_2504_04233.isTrigger_iff (G := H)]
  constructor
  · rintro ⟨u, v, huv, rfl, hadj, hu, hv⟩
    exact ⟨e u, e v, e.injective.ne huv, by ext x; simp, e.map_adj_iff.mpr hadj,
      (himg u).trans hu, (himg v).trans hv⟩
  · rintro ⟨u, v, huv, hmap, hadj, hu, hv⟩
    refine ⟨e.symm u, e.symm v, e.symm.injective.ne huv, ?_, e.map_adj_iff.mp (by simpa using hadj),
      by rw [← himg (e.symm u), e.apply_symm_apply, hu],
      by rw [← himg (e.symm v), e.apply_symm_apply, hv]⟩
    ext x; simpa only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      e.injective.eq_iff, exists_eq_right, Finset.mem_insert, Finset.mem_singleton,
      e.eq_symm_apply] using Finset.ext_iff.mp hmap (e x)

/-- The finset of all triggers of a finite graph `G`. -/
noncomputable def triggersFinset [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun S : Finset V ↦ IsTrigger G S
lemma triggersFinset_def [Fintype V] (G : SimpleGraph V) :
    triggersFinset G = by classical exact Finset.univ.filter fun S : Finset V ↦ IsTrigger G S :=
  rfl
@[simp, grind =] lemma mem_triggersFinset [Fintype V] {G : SimpleGraph V} {S : Finset V} :
    S ∈ triggersFinset G ↔ IsTrigger G S := by classical simp [triggersFinset]
theorem not_isFloodingCascadeSet_of_isTrigger {G : SimpleGraph V} {S : Finset V} {C : Set V}
    (hS : IsTrigger G S) (hdisj : Disjoint (S : Set V) C) : ¬ IsFloodingCascadeSet G C := by
  classical
  obtain ⟨u, v, _, rfl, hadj, hu, hv⟩ := isTrigger_iff.mp hS
  refine not_isFloodingCascadeSet_of_disjoint_unstable ⟨u, by simp⟩ hdisj.symm fun x hx ↦ ?_
  have hss : ∀ {a b : V}, (G.neighborSet a).ncard = 2 → G.Adj a b → b ∈ ({u, v} : Finset V) →
      (G.neighborSet a \ (({u, v} : Finset V) : Set V)).Subsingleton := fun {a b} hdeg hab hb ↦ by
    have hfa : (G.neighborSet a).Finite := by
      by_contra hinf; have := Set.Infinite.ncard hinf; omega
    have hnc : (G.neighborSet a \ {b}).ncard = 1 := by
      have := Set.ncard_sdiff_singleton_of_mem (show b ∈ G.neighborSet a from hab); omega
    have := (hfa.sdiff (t := (({u, v} : Finset V) : Set V))).to_subtype
    exact Set.ncard_le_one_iff_subsingleton.mp ((Set.ncard_le_ncard
      (Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.mpr hb)) hfa.sdiff).trans_eq hnc)
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> [exact hss hu hadj (by simp); exact hss hv hadj.symm (by simp)]

/-- Corollary `\label{Jackson Cor}` (Finset form): if `S` is a trigger and `(S : Set V) ⊆ Cᶜ`,
then `C ∉ floodFinsets G`. -/
theorem not_mem_floodFinsets_of_isTrigger [Fintype V] {G : SimpleGraph V} {S C : Finset V}
    (hS : IsTrigger G S) (hsub : (S : Set V) ⊆ (C : Set V)ᶜ) : C ∉ floodFinsets G := by
  rw [mem_floodFinsets]
  exact not_isFloodingCascadeSet_of_isTrigger hS (Set.subset_compl_iff_disjoint_right.mp hsub)

private lemma two_le_ncard_neighborSet_of_not_iso_leaf [Finite V] {G : SimpleGraph V} {v : V}
    (hv : ¬ ((G.neighborSet v).Subsingleton)) : 2 ≤ (G.neighborSet v).ncard := by
  have := nontrivial_of_not_subsingleton hv
  rw [← Set.one_lt_ncard_iff_nontrivial] at this; omega

/-- Lemma `\label{trigger flood}` (Set form): if `u ≠ v` are neither isolated nor leaves, then
`{u, v}ᶜ` floods `G` iff `{u, v}` is not a trigger. -/
theorem isFloodingCascadeSet_compl_pair_iff_not_isTrigger [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hu : ¬ ((G.neighborSet u).Subsingleton)) (hv : ¬ ((G.neighborSet v).Subsingleton)) :
    IsFloodingCascadeSet G (({u, v} : Set V)ᶜ) ↔ ¬ IsTrigger G {u, v} := by
  constructor
  · exact fun hf ht ↦ not_isFloodingCascadeSet_of_isTrigger ht (by simp [disjoint_compl_right]) hf
  · intro hntrig
    let C : Set V := ({u, v} : Set V)ᶜ
    have step_mem : ∀ x : V, (G.neighborSet x ∩ C).Nontrivial → x ∈ cascadeStep G C := fun x hx ↦
      Or.inr (let ⟨a, ha, b, hb, hab⟩ := hx; ⟨a, ha.2, b, hb.2, hab, ha.1, hb.1⟩)
    by_cases hadj : G.Adj u v
    · rw [isTrigger_pair_iff] at hntrig; push Not at hntrig
      have hne : (G.neighborSet u).ncard ≠ 2 ∨ (G.neighborSet v).ncard ≠ 2 := by
        by_contra hboth; push Not at hboth; exact absurd hboth.2 (hntrig huv hadj hboth.1)
      have flood_from : ∀ {a b : V}, G.Adj a b → ¬ ((G.neighborSet a).Subsingleton) →
          ¬ ((G.neighborSet b).Subsingleton) → (G.neighborSet a).ncard ≠ 2 →
          ({a, b} : Set V) = {u, v} → IsFloodingCascadeSet G C :=
        fun {a b} hadj_ab ha hb hne_a hset ↦ by
        have h3 := two_le_ncard_neighborSet_of_not_iso_leaf ha
        have hnc := Set.ncard_sdiff_singleton_of_mem (show b ∈ G.neighborSet a from hadj_ab)
        have ha_sub : G.neighborSet a \ {b} ⊆ G.neighborSet a ∩ C := fun x ⟨hax, hxb⟩ ↦
          ⟨hax, by change x ∉ ({u, v} : Set V); rw [← hset]; simp [G.ne_of_adj hax.symm, hxb]⟩
        have ha_step : a ∈ cascadeStep G C :=
          step_mem a ((Set.one_lt_ncard_iff_nontrivial.mp (by omega)).mono ha_sub)
        obtain ⟨w, hbw, hwu⟩ := (nontrivial_of_not_subsingleton hb).exists_ne a
        have hwC : w ∈ C := by
          change w ∉ ({u, v} : Set V); rw [← hset]; simp [hwu, G.ne_of_adj hbw.symm]
        rw [← isFloodingCascadeSet_cascadeStep_iff]
        refine cascadeStep_eq_univ_floods (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
        by_cases hx : x ∈ ({u, v} : Set V)
        · rw [← hset] at hx; rcases hx with rfl | rfl
          · exact subset_cascadeStep G _ ha_step
          · exact Or.inr ⟨a, ha_step, w, subset_cascadeStep G C hwC, hwu.symm, hadj_ab.symm, hbw⟩
        · exact subset_cascadeStep G _ (subset_cascadeStep G _ hx)
      rcases hne with hu2 | hv2
      · exact flood_from hadj hu hv hu2 rfl
      · exact flood_from hadj.symm hv hu hv2 (Set.pair_comm v u)
    · have hsub : ∀ w ∈ ({u, v} : Set V), G.neighborSet w ⊆ G.neighborSet w ∩ C := fun w hw x hx ↦
        ⟨hx, fun h ↦ by
          rcases hw with rfl | rfl <;> rcases h with rfl | rfl <;>
            first | exact G.loopless.irrefl _ hx | exact hadj hx | exact hadj hx.symm⟩
      have hstep_uv : ∀ w ∈ ({u, v} : Set V), ¬ ((G.neighborSet w).Subsingleton) →
          w ∈ cascadeStep G C := fun w hw hnw ↦
        step_mem w ((nontrivial_of_not_subsingleton hnw).mono (hsub w hw))
      refine cascadeStep_eq_univ_floods (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
      by_cases hx : x ∈ ({u, v} : Set V)
      · rcases hx with rfl | rfl <;> [exact hstep_uv _ (by simp) hu; exact hstep_uv _ (by simp) hv]
      · exact subset_cascadeStep G C hx

/-- Lemma `\label{trigger flood}` (Finset form): if `u ≠ v` are neither isolated nor leaves,
then `Finset.univ \ {u, v} ∈ floodFinsets G ↔ ¬ IsTrigger G {u, v}`. -/
theorem sdiff_pair_mem_floodFinsets_iff_not_isTrigger [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hu : ¬ ((G.neighborSet u).Subsingleton)) (hv : ¬ ((G.neighborSet v).Subsingleton)) :
    Finset.univ \ {u, v} ∈ floodFinsets G ↔ ¬ IsTrigger G {u, v} := by
  rw [mem_floodFinsets]
  convert isFloodingCascadeSet_compl_pair_iff_not_isTrigger huv hu hv using 2; ext x; simp

private lemma two_mul_choose_two_int (m : ℕ) :
    2 * ((m.choose 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith


private lemma choose_two_sub_choose_two_int {n l : ℕ} (hln : l ≤ n) :
    ((n.choose 2 : ℕ) : ℤ) - (((n - l).choose 2 : ℕ) : ℤ) =
      ((n : ℤ) - 1) * (l : ℤ) - ((l.choose 2 : ℕ) : ℤ) := by
  have h1 := two_mul_choose_two_int n; have h2 := two_mul_choose_two_int (n - l)
  have h3 := two_mul_choose_two_int l; rw [Int.ofNat_sub hln] at h2; nlinarith

private lemma not_isIsolated_or_isLeaf_of_ncard_eq_two {G : SimpleGraph V} {v : V}
    (h2 : (G.neighborSet v).ncard = 2) : ¬ (G.neighborSet v).Subsingleton := by
  intro h
  have hfin : (G.neighborSet v).Finite := h.finite
  letI : Finite (G.neighborSet v) := hfin.to_subtype
  have := Set.ncard_le_one_iff_subsingleton.mpr h
  omega

/-- Theorem `\label{triggers}`: for a finite graph `G` with `2 ≤ Fintype.card V`, the number of
triggers is $\binom{n}{2} - (n - 1)(n - c_{n - 1}) + \binom{n - c_{n - 1}}{2} - c_{n - 2}$. -/
theorem card_triggersFinset_eq [Fintype V] (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    ((triggersFinset G).card : ℤ) =
      ((Fintype.card V).choose 2 : ℤ) -
        ((Fintype.card V : ℤ) - 1) *
          ((Fintype.card V : ℤ) - (floodPolynomial G).coeff (Fintype.card V - 1)) +
        (((Fintype.card V - floodCount G (Fintype.card V - 1)).choose 2 : ℕ) : ℤ) -
        (floodPolynomial G).coeff (Fintype.card V - 2) := by
  classical
  let n := Fintype.card V; let L := isolatedOrLeafFinset G
  let P2 : Finset (Finset V) := Finset.univ.powersetCard 2
  let P2flood := P2.filter fun S ↦ Sᶜ ∈ floodFinsets G
  let P2nonflood := P2.filter fun S ↦ Sᶜ ∉ floodFinsets G
  let P2hitsL := P2.filter fun S ↦ ¬ Disjoint S L
  let P2disjL := P2.filter fun S ↦ Disjoint S L
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hP2card : P2.card = n.choose 2 := by simp [P2, n]
  have hflood_eq : P2flood.card = floodCount G (n - 2) := by
    rw [floodCount_def]
    refine Finset.card_bij (fun S _ ↦ Sᶜ) (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ compl_inj_iff.mp h)
      fun C hC ↦ ?_
    · obtain ⟨hSP2, hScf⟩ := Finset.mem_filter.mp hS
      have := (Finset.mem_powersetCard.mp hSP2).2; have := Finset.card_compl S
      exact Finset.mem_filter.mpr ⟨hScf, by omega⟩
    · obtain ⟨hCf, hCcard⟩ := Finset.mem_filter.mp hC; have := Finset.card_compl C
      exact ⟨Cᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by omega⟩, by simpa [compl_compl] using hCf⟩, compl_compl C⟩
  have hsplit1 : P2flood.card + P2nonflood.card = P2.card :=
    Finset.card_filter_add_card_filter_not _
  have hdisjL_card : P2disjL.card = (n - L.card).choose 2 := by
    have heq : P2disjL = (Finset.univ \ L).powersetCard 2 := by
      ext S; simp only [P2disjL, P2, Finset.mem_filter, Finset.mem_powersetCard, true_and,
        Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ, Finset.disjoint_left]; tauto
    rw [heq, Finset.card_powersetCard, Finset.card_sdiff]; simp [n]
  have hsplit2 : P2disjL.card + P2hitsL.card = P2.card :=
    Finset.card_filter_add_card_filter_not _
  have hnonflood_eq : P2nonflood = triggersFinset G ∪ P2hitsL := by
    ext S; simp only [P2nonflood, P2hitsL, Finset.mem_union, Finset.mem_filter, mem_triggersFinset]
    refine ⟨?_, ?_⟩
    · rintro ⟨hSP2, hSnf⟩
      by_cases hdisj : Disjoint S L
      · left; obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hSP2).2
        have hnl : ∀ w ∈ ({u, v} : Finset V), ¬ ((G.neighborSet w).Subsingleton) := fun w hw ↦ by
          rw [← mem_isolatedOrLeafFinset]; exact Finset.disjoint_left.mp hdisj hw
        rw [← show Finset.univ \ {u, v} = ({u, v} : Finset V)ᶜ by ext x; simp] at hSnf
        exact not_not.mp ((sdiff_pair_mem_floodFinsets_iff_not_isTrigger huv
          (hnl u (by simp)) (hnl v (by simp))).not.mp hSnf)
      · exact Or.inr ⟨hSP2, hdisj⟩
    · rintro (htrig | ⟨hSP2, hdisj⟩)
      · obtain ⟨u, v, huv, rfl, _, _, _⟩ := isTrigger_iff.mp htrig
        exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair huv⟩,
          not_mem_floodFinsets_of_isTrigger htrig (by rw [Finset.coe_compl, compl_compl])⟩
      · exact ⟨hSP2, fun hScf ↦ hdisj (Finset.disjoint_left.mpr fun v hvS hvL ↦
          (Finset.mem_compl.mp (isolatedOrLeafFinset_subset_of_mem_floodFinsets hScf hvL)) hvS)⟩
  have hdisj_trig_hits : Disjoint (triggersFinset G) P2hitsL := by
    rw [Finset.disjoint_left]; intro S hS hhits
    obtain ⟨u, v, _, rfl, _, hu, hv⟩ := isTrigger_iff.mp (mem_triggersFinset.mp hS)
    refine (Finset.mem_filter.mp hhits).2 (Finset.disjoint_left.mpr fun w hw hwL ↦ ?_)
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact not_isIsolated_or_isLeaf_of_ncard_eq_two hu (mem_isolatedOrLeafFinset.mp hwL)
    · rw [Finset.mem_singleton.mp hw] at hwL
      exact not_isIsolated_or_isLeaf_of_ncard_eq_two hv (mem_isolatedOrLeafFinset.mp hwL)
  have hP2nonflood_card : P2nonflood.card = (triggersFinset G).card + P2hitsL.card :=
    hnonflood_eq ▸ Finset.card_union_of_disjoint hdisj_trig_hits
  have htrig_int : ((triggersFinset G).card : ℤ) + (floodCount G (n - 2) : ℤ) =
      (((n - L.card).choose 2 : ℕ) : ℤ) := by exact_mod_cast (by omega :
    (triggersFinset G).card + floodCount G (n - 2) = (n - L.card).choose 2)
  have hid := choose_two_sub_choose_two_int (by simpa [n] using L.card_le_univ : L.card ≤ n)
  change ((triggersFinset G).card : ℤ) =
    ((n.choose 2 : ℕ) : ℤ) - ((n : ℤ) - 1) * ((n : ℤ) - (floodPolynomial G).coeff (n - 1)) +
      (((n - floodCount G (n - 1)).choose 2 : ℕ) : ℤ) - (floodPolynomial G).coeff (n - 2)
  rw [← card_isolatedOrLeafFinset_eq_sub_floodCount G,
    ← card_isolatedOrLeafFinset_eq_sub_coeff_floodPolynomial G, coeff_floodPolynomial G (n - 2)]
  linarith [hid, htrig_int]

end Papers.arxiv_2504_04233
