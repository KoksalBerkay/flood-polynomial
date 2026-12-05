import FloodPolynomial.TripleAbstract
import FloodPolynomial.SourceBridge
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # The third coefficient of the flood polynomial

The coefficient of `x ^ (N - 3)` counts three-element dry sets whose complement floods. A dry
set fails to flood exactly when it contains a nonempty stuck part, one in which every vertex has
at most one neighbor outside. Sorting three-element dry sets by their internal structure gives
the formula `coeff_card_sub_three`, and hence the invariance of `tripleSignature`. -/

namespace FloodPolynomial

open SimpleGraph Polynomial Papers.arxiv_2504_04233

section Stuck

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every vertex of `S` has at most one neighbor outside `S`. -/
def Stuck (S : Finset V) : Prop := ∀ v ∈ S, (Sᶜ.filter (G.Adj v)).card ≤ 1

instance (S : Finset V) : Decidable (Stuck G S) := by unfold Stuck; infer_instance

omit [DecidableEq V] in
theorem mem_floodStep {wet : Finset V} {v : V} :
    v ∈ floodStep G wet ↔ v ∈ wet ∨ 2 ≤ (wet.filter (G.Adj v)).card := by
  unfold floodStep
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by convert h)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by convert h)

/-- A seed set floods exactly when no nonempty part of its complement is stuck. -/
theorem floods_iff_no_stuck (seed : Finset V) :
    Floods G seed ↔ ∀ S : Finset V, S.Nonempty → S ⊆ seedᶜ → ¬ Stuck G S := by
  constructor
  · rintro ⟨r, hr⟩ S hne hS hst
    have key : ∀ k, Disjoint S ((floodStep G)^[k] seed) := by
      intro k
      induction k with
      | zero => exact Finset.subset_compl_iff_disjoint_right.mp hS
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rw [Finset.disjoint_left] at ih ⊢
        intro v hvS hv
        rcases (mem_floodStep G).mp hv with h | h
        · exact ih hvS h
        · have hsub : ((floodStep G)^[k] seed).filter (G.Adj v) ⊆ Sᶜ.filter (G.Adj v) := by
            intro w hw
            rw [Finset.mem_filter] at hw ⊢
            exact ⟨Finset.mem_compl.mpr (fun hwS => ih hwS hw.1), hw.2⟩
          have h1 := Finset.card_le_card hsub
          have h2 := hst v hvS
          omega
    obtain ⟨v, hv⟩ := hne
    exact Finset.disjoint_left.mp (key r) hv (hr ▸ Finset.mem_univ v)
  · intro h
    suffices H : ∀ n (s : Finset V), sᶜ.card = n →
        (∀ S : Finset V, S.Nonempty → S ⊆ sᶜ → ¬ Stuck G S) → Floods G s from
      H _ seed rfl h
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro s hn hs
    by_cases hu : s = Finset.univ
    · exact ⟨0, hu⟩
    · have hne : sᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        exact hu (by simpa using he)
      have hns := hs sᶜ hne (subset_refl _)
      unfold Stuck at hns
      push Not at hns
      obtain ⟨v, hv, hcard⟩ := hns
      rw [compl_compl] at hcard
      have hvs : v ∉ s := Finset.mem_compl.mp hv
      have hsub : s ⊆ floodStep G s := subset_floodStep G s
      have hvs' : v ∈ floodStep G s := (mem_floodStep G).mpr (Or.inr hcard)
      have hlt : (floodStep G s)ᶜ.card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.compl_subset_compl.mpr hsub, fun he => ?_⟩
        have hv2 : v ∈ sᶜ := Finset.mem_compl.mpr hvs
        rw [← he] at hv2
        exact Finset.mem_compl.mp hv2 hvs'
      obtain ⟨r, hr⟩ := ih _ hlt (floodStep G s) rfl
        (fun S hS hSs => hs S hS (hSs.trans (Finset.compl_subset_compl.mpr hsub)))
      exact ⟨r + 1, by rw [Function.iterate_succ_apply]; exact hr⟩

/-- Number of flooding seed sets of a given size, with a decidable flooding test. -/
def floodCount (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter fun s =>
    s.card = k ∧ ∀ S ∈ sᶜ.powerset, S.Nonempty → ¬ Stuck G S).card

theorem coeff_floodPolynomial_eq_floodCount (k : ℕ) :
    (floodPolynomial G).coeff k = floodCount G k := by
  classical
  unfold floodPolynomial floodCount
  rw [finsetSum_coeff, Finset.sum_filter, Finset.card_filter, Finset.powerset_univ]
  push_cast
  apply Finset.sum_congr rfl
  intro s _
  rw [coeff_X_pow]
  have hiff : Floods G s ↔ ∀ S ∈ sᶜ.powerset, S.Nonempty → ¬ Stuck G S := by
    rw [floods_iff_no_stuck]
    simp only [Finset.mem_powerset]
    exact ⟨fun h S hS hne => h S hne hS, fun h S hne hS => h S hS hne⟩
  simp only [hiff]
  split_ifs <;> first | rfl | simp_all

theorem floodCount_eq_zero {k : ℕ} (hk : Fintype.card V < k) : floodCount G k = 0 := by
  unfold floodCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ h
  have := Finset.card_le_univ s
  omega

/-- The complement of a three-element set floods. -/
def FloodsCompl (D : Finset V) : Prop := ∀ S ∈ D.powerset, S.Nonempty → ¬ Stuck G S

instance (D : Finset V) : Decidable (FloodsCompl G D) := by unfold FloodsCompl; infer_instance

theorem floodCount_card_sub_three (h3 : 3 ≤ Fintype.card V) :
    floodCount G (Fintype.card V - 3) =
      (((Finset.univ : Finset V).powersetCard 3).filter (FloodsCompl G)).card := by
  unfold floodCount
  refine Finset.card_bij' (fun s _ => sᶜ) (fun D _ => Dᶜ) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, hs.2.2⟩
    rw [Finset.card_compl]; have := Finset.card_le_univ s; omega
  · intro D hD
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hD
    rw [Finset.mem_filter, compl_compl]
    refine ⟨Finset.mem_univ _, ?_, hD.2⟩
    rw [Finset.card_compl]; omega
  · intro s _; exact compl_compl s
  · intro D _; exact compl_compl D

end Stuck

section Triples

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbors of `v` inside `D`. -/
def innerDeg (D : Finset V) (v : V) : ℕ := (D.filter (G.Adj v)).card

/-- Every vertex of `D` has degree at least two. -/
def Elig (D : Finset V) : Prop := ∀ v ∈ D, 2 ≤ G.degree v

/-- A two-element set spanning an edge between two vertices of degree two. -/
def TrigPair (P : Finset V) : Prop :=
  ∃ u ∈ P, ∃ w ∈ P, u ≠ w ∧ G.Adj u w ∧ G.degree u = 2 ∧ G.degree w = 2

instance (P : Finset V) : Decidable (TrigPair G P) := by unfold TrigPair; infer_instance

/-- Number of trigger pairs inside `D`. -/
def trigIn (D : Finset V) : ℕ := ((D.powersetCard 2).filter (TrigPair G)).card

/-- Twice the number of edges inside `D`. -/
def edgeSum (D : Finset V) : ℕ := ∑ v ∈ D, innerDeg G D v

/-- Induced path on three vertices, all of degree two. -/
def IsDegTwoPath (D : Finset V) : Prop := edgeSum G D = 4 ∧ ∀ v ∈ D, G.degree v = 2

/-- Triangle on three vertices of degree two, that is, a triangle component. -/
def IsDegTwoTriangle (D : Finset V) : Prop := edgeSum G D = 6 ∧ ∀ v ∈ D, G.degree v = 2

/-- Triangle with all degrees at most three and at most one vertex of degree two. -/
def IsLowTriangle (D : Finset V) : Prop :=
  edgeSum G D = 6 ∧ (∀ v ∈ D, G.degree v ≤ 3) ∧ (D.filter fun v => G.degree v = 2).card ≤ 1

/-- Induced path whose ends have degree two and whose middle vertex has degree three. -/
def IsLowPath (D : Finset V) : Prop :=
  edgeSum G D = 4 ∧ ∀ v ∈ D, G.degree v = innerDeg G D v + 1

instance (D : Finset V) : Decidable (Elig G D) := by unfold Elig; infer_instance
instance (D : Finset V) : Decidable (IsDegTwoPath G D) := by unfold IsDegTwoPath; infer_instance
instance (D : Finset V) : Decidable (IsDegTwoTriangle G D) := by
  unfold IsDegTwoTriangle; infer_instance
instance (D : Finset V) : Decidable (IsLowTriangle G D) := by
  unfold IsLowTriangle; infer_instance
instance (D : Finset V) : Decidable (IsLowPath G D) := by unfold IsLowPath; infer_instance

/-- Number of three-element sets with a given property. -/
def tripleCount (p : Finset V → Prop) [DecidablePred p] : ℕ :=
  (((Finset.univ : Finset V).powersetCard 3).filter p).card

/-- The signed count of three-vertex configurations that the flood polynomial determines. -/
def tripleSignature : ℤ :=
  (tripleCount (IsDegTwoPath G) : ℤ) + 2 * tripleCount (IsDegTwoTriangle G) -
    tripleCount (IsLowTriangle G) - tripleCount (IsLowPath G)

end Triples

section Bridge

open TripleAbstract

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem inner_le_two : ∀ (x y z : Bool) (T : Finset (Fin 3)) (i : Fin 3),
    inner (adj x y z) T i ≤ 2 := by decide

theorem card_compl_filter_adj (S : Finset V) (v : V) :
    (Sᶜ.filter (G.Adj v)).card = G.degree v - (S.filter (G.Adj v)).card := by
  have hsplit : (Finset.univ.filter (G.Adj v)) =
      (S.filter (G.Adj v)) ∪ (Sᶜ.filter (G.Adj v)) := by
    ext w; by_cases hw : w ∈ S <;> simp [hw]
  have hdisj : Disjoint (S.filter (G.Adj v)) (Sᶜ.filter (G.Adj v)) :=
    Finset.disjoint_filter_filter disjoint_compl_right
  have hdeg : G.degree v = (Finset.univ.filter (G.Adj v)).card := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  rw [hdeg, hsplit, Finset.card_union_eq_card_add_card.mpr hdisj]
  omega

theorem card_filter_adj_le_degree (S : Finset V) (v : V) :
    (S.filter (G.Adj v)).card ≤ G.degree v := by
  have := card_compl_filter_adj G Sᶜ v
  rw [compl_compl] at this
  have h2 := card_compl_filter_adj G S v
  omega

/-- Data of a triple given by an embedding of `Fin 3`. -/
def capDeg (f : Fin 3 ↪ V) (i : Fin 3) : ℕ := min (G.degree (f i)) 4

def tripleAdj (f : Fin 3 ↪ V) : Fin 3 → Fin 3 → Bool :=
  adj (decide (G.Adj (f 0) (f 1))) (decide (G.Adj (f 0) (f 2))) (decide (G.Adj (f 1) (f 2)))

omit [Fintype V] [DecidableEq V] in
theorem tripleAdj_iff (f : Fin 3 ↪ V) (i j : Fin 3) :
    tripleAdj G f i j = true ↔ G.Adj (f i) (f j) := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact decide_eq_true_iff
    | exact decide_eq_true_iff.trans (G.adj_comm _ _)
    | exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h (G.loopless.irrefl _)⟩

omit [Fintype V] [DecidableEq V] in
theorem inner_map (f : Fin 3 ↪ V) (T : Finset (Fin 3)) (i : Fin 3) :
    ((T.map f).filter (G.Adj (f i))).card = inner (tripleAdj G f) T i := by
  rw [Finset.filter_map, Finset.card_map]
  unfold inner
  congr 1
  apply Finset.filter_congr
  intro j _
  simp [tripleAdj_iff]

omit [Fintype V] [DecidableEq V] in
theorem inner_tripleAdj_le_two (f : Fin 3 ↪ V) (T : Finset (Fin 3)) (i : Fin 3) :
    inner (tripleAdj G f) T i ≤ 2 := inner_le_two _ _ _ T i

theorem stuck_map (f : Fin 3 ↪ V) (T : Finset (Fin 3)) :
    Stuck G (T.map f) ↔ stuck (capDeg G f) (tripleAdj G f) T := by
  unfold Stuck stuck capDeg
  rw [Finset.forall_mem_map]
  apply forall_congr'; intro i; apply forall_congr'; intro _
  rw [card_compl_filter_adj, inner_map]
  have := inner_tripleAdj_le_two G f T i
  omega

theorem floodsCompl_map (f : Fin 3 ↪ V) :
    FloodsCompl G (Finset.univ.map f) ↔ floods (capDeg G f) (tripleAdj G f) := by
  unfold FloodsCompl floods
  constructor
  · intro h T _ hT hst
    exact h (T.map f) (Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ _)))
      (hT.map) ((stuck_map G f T).mpr hst)
  · intro h S hS hne hst
    rw [Finset.mem_powerset] at hS
    set T := Finset.univ.filter fun i => f i ∈ S
    have hTS : T.map f = S := by
      ext v
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, T]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hS hv)
        exact ⟨i, hv, rfl⟩
    rw [← hTS] at hne hst
    exact h T (Finset.mem_powerset.mpr (Finset.subset_univ _)) (Finset.map_nonempty.mp hne)
      ((stuck_map G f T).mp hst)

omit [DecidableEq V] in
theorem elig_map (f : Fin 3 ↪ V) : Elig G (Finset.univ.map f) ↔ elig (capDeg G f) := by
  unfold Elig elig capDeg
  rw [Finset.forall_mem_map]
  simp only [Finset.mem_univ, true_implies]
  apply forall_congr'; intro i; omega

theorem trigIn_map (f : Fin 3 ↪ V) : trigIn G (Finset.univ.map f) = trig (capDeg G f) (tripleAdj G f) := by
  unfold trigIn trig
  rw [Finset.powersetCard_map, Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro P _
  simp only [Function.comp, TrigPair, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
    Finset.mem_map, capDeg, tripleAdj_iff]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, hne, ha, hdi, hdj⟩
    exact ⟨i, hi, j, hj, fun h => hne (h ▸ rfl), ha, by omega, by omega⟩
  · rintro ⟨i, hi, j, hj, hne, ha, hdi, hdj⟩
    exact ⟨f i, ⟨i, hi, rfl⟩, f j, ⟨j, hj, rfl⟩, f.injective.ne hne, ha, by omega, by omega⟩

omit [Fintype V] [DecidableEq V] in
theorem edgeSum_map (f : Fin 3 ↪ V) :
    FloodPolynomial.edgeSum G (Finset.univ.map f) = TripleAbstract.edgeSum (tripleAdj G f) := by
  unfold FloodPolynomial.edgeSum TripleAbstract.edgeSum innerDeg
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  exact inner_map G f Finset.univ i

omit [Fintype V] [DecidableEq V] in
theorem innerDeg_map (f : Fin 3 ↪ V) (i : Fin 3) :
    innerDeg G (Finset.univ.map f) (f i) = inner (tripleAdj G f) Finset.univ i :=
  inner_map G f Finset.univ i

omit [DecidableEq V] in
theorem isP_map (f : Fin 3 ↪ V) :
    IsDegTwoPath G (Finset.univ.map f) ↔ isP (capDeg G f) (tripleAdj G f) := by
  unfold IsDegTwoPath isP capDeg
  rw [edgeSum_map, Finset.forall_mem_map]
  simp only [Finset.mem_univ, true_implies]
  apply and_congr Iff.rfl
  apply forall_congr'; intro i; omega

omit [DecidableEq V] in
theorem isK_map (f : Fin 3 ↪ V) :
    IsDegTwoTriangle G (Finset.univ.map f) ↔ isK (capDeg G f) (tripleAdj G f) := by
  unfold IsDegTwoTriangle isK capDeg
  rw [edgeSum_map, Finset.forall_mem_map]
  simp only [Finset.mem_univ, true_implies]
  apply and_congr Iff.rfl
  apply forall_congr'; intro i; omega

omit [DecidableEq V] in
theorem isTau_map (f : Fin 3 ↪ V) :
    IsLowTriangle G (Finset.univ.map f) ↔ isTau (capDeg G f) (tripleAdj G f) := by
  unfold IsLowTriangle isTau capDeg
  rw [edgeSum_map, Finset.forall_mem_map, Finset.filter_map, Finset.card_map]
  simp only [Finset.mem_univ, true_implies]
  apply and_congr Iff.rfl
  apply and_congr
  · apply forall_congr'; intro i; omega
  · have : Finset.univ.filter ((fun v => G.degree v = 2) ∘ f) =
        Finset.univ.filter fun i => min (G.degree (f i)) 4 = 2 := by
      apply Finset.filter_congr; intro i _; simp only [Function.comp]; omega
    rw [this]

omit [DecidableEq V] in
theorem isPi_map (f : Fin 3 ↪ V) :
    IsLowPath G (Finset.univ.map f) ↔ isPi (capDeg G f) (tripleAdj G f) := by
  unfold IsLowPath isPi capDeg
  rw [edgeSum_map, Finset.forall_mem_map]
  simp only [Finset.mem_univ, true_implies, innerDeg_map]
  apply and_congr Iff.rfl
  apply forall_congr'; intro i
  have := inner_tripleAdj_le_two G f Finset.univ i
  omega

theorem inner_le_capDeg (f : Fin 3 ↪ V) (i : Fin 3) :
    inner (tripleAdj G f) Finset.univ i ≤ capDeg G f i := by
  have h1 := inner_tripleAdj_le_two G f Finset.univ i
  have h2 := card_filter_adj_le_degree G (Finset.univ.map f) (f i)
  rw [inner_map] at h2
  unfold capDeg
  omega

/-- The signed contribution of one triple. -/
def tripleTerm (D : Finset V) : ℤ :=
  (if Elig G D then 1 - (trigIn G D : ℤ) else 0) + (if IsDegTwoPath G D then 1 else 0) +
    2 * (if IsDegTwoTriangle G D then 1 else 0) - (if IsLowTriangle G D then 1 else 0) -
    (if IsLowPath G D then 1 else 0)

theorem triple_identity_map (f : Fin 3 ↪ V) :
    (if FloodsCompl G (Finset.univ.map f) then (1 : ℤ) else 0) =
      tripleTerm G (Finset.univ.map f) := by
  have hcap : ∀ i, capDeg G f i < 5 := fun i => by unfold capDeg; omega
  have hd : (![((⟨capDeg G f 0, hcap 0⟩ : Fin 5) : ℕ), (⟨capDeg G f 1, hcap 1⟩ : Fin 5),
      (⟨capDeg G f 2, hcap 2⟩ : Fin 5)] : Fin 3 → ℕ) = capDeg G f := by
    funext i; fin_cases i <;> rfl
  have key := identity_capped ⟨capDeg G f 0, hcap 0⟩ ⟨capDeg G f 1, hcap 1⟩ ⟨capDeg G f 2, hcap 2⟩
    (decide (G.Adj (f 0) (f 1))) (decide (G.Adj (f 0) (f 2))) (decide (G.Adj (f 1) (f 2)))
  rw [hd] at key
  have key' := key (inner_le_capDeg G f)
  change (if floods (capDeg G f) (tripleAdj G f) then (1 : ℤ) else 0) =
    rhs (capDeg G f) (tripleAdj G f) at key'
  unfold tripleTerm
  unfold rhs at key'
  simp only [floodsCompl_map, elig_map, trigIn_map, isP_map, isK_map, isTau_map, isPi_map]
  exact key'

omit [Fintype V] in
theorem exists_embedding_of_card_three {D : Finset V} (hD : D.card = 3) :
    ∃ f : Fin 3 ↪ V, Finset.univ.map f = D := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hD
  refine ⟨⟨![a, b, c], ?_⟩, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩

theorem triple_identity {D : Finset V} (hD : D.card = 3) :
    (if FloodsCompl G D then (1 : ℤ) else 0) = tripleTerm G D := by
  obtain ⟨f, rfl⟩ := exists_embedding_of_card_three hD
  exact triple_identity_map G f

end Bridge

section Assembly

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices of degree at least two. -/
def eligFinset : Finset V := Finset.univ.filter fun v => 2 ≤ G.degree v

/-- Two-element sets that are triggers. -/
def trigFinset : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard 2).filter (TrigPair G)

theorem filter_elig_eq :
    ((Finset.univ : Finset V).powersetCard 3).filter (Elig G) = (eligFinset G).powersetCard 3 := by
  ext D
  simp only [Finset.mem_filter, Finset.mem_powersetCard, true_and, Elig,
    eligFinset, Finset.subset_iff, Finset.mem_univ]
  tauto

theorem trigIn_eq (D : Finset V) : trigIn G D = ((trigFinset G).filter (· ⊆ D)).card := by
  unfold trigIn trigFinset
  congr 1
  ext P
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  tauto

theorem trig_mem_pair {P : Finset V} (hP : P ∈ trigFinset G) :
    ∃ u w, u ≠ w ∧ P = {u, w} ∧ G.Adj u w ∧ G.degree u = 2 ∧ G.degree w = 2 := by
  unfold trigFinset TrigPair at hP
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hP
  obtain ⟨⟨_, h2⟩, u, hu, w, hw, huw, ha, hdu, hdw⟩ := hP
  refine ⟨u, w, huw, ?_, ha, hdu, hdw⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [h2, Finset.card_pair huw]

theorem trig_subset_elig {P : Finset V} (hP : P ∈ trigFinset G) :
    P ⊆ eligFinset G ∧ P.card = 2 := by
  obtain ⟨u, w, huw, rfl, _, hdu, hdw⟩ := trig_mem_pair G hP
  refine ⟨?_, Finset.card_pair huw⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [eligFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hx with rfl | rfl <;> omega

omit [Fintype V] in
theorem card_supersets {E P : Finset V} (hP : P ⊆ E) (h2 : P.card = 2) :
    ((E.powersetCard 3).filter (P ⊆ ·)).card = E.card - 2 := by
  rw [← h2, ← Finset.card_sdiff_of_subset hP]
  symm
  refine Finset.card_bij (fun w _ => insert w P) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_sdiff] at hw
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset hw.1 hP, ?_⟩, Finset.subset_insert _ _⟩
    rw [Finset.card_insert_of_notMem hw.2, h2]
  · intro a ha b hb hab
    rw [Finset.mem_sdiff] at ha hb
    have : a ∈ insert b P := hab ▸ Finset.mem_insert_self a P
    rcases Finset.mem_insert.mp this with h | h
    · exact h
    · exact absurd h ha.2
  · intro D hD
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hD
    obtain ⟨⟨hDE, hD3⟩, hPD⟩ := hD
    have hc : (D \ P).card = 1 := by rw [Finset.card_sdiff_of_subset hPD]; omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
    have hwD : w ∈ D \ P := hw ▸ Finset.mem_singleton_self w
    rw [Finset.mem_sdiff] at hwD
    refine ⟨w, Finset.mem_sdiff.mpr ⟨hDE hwD.1, hwD.2⟩, ?_⟩
    ext x
    constructor
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hwD.1
      · exact hPD hx
    · intro hx
      by_cases hxP : x ∈ P
      · exact Finset.mem_insert_of_mem hxP
      · have hx' : x ∈ D \ P := Finset.mem_sdiff.mpr ⟨hx, hxP⟩
        rw [hw, Finset.mem_singleton] at hx'
        rw [hx']
        exact Finset.mem_insert_self _ _

theorem sum_trigIn :
    ∑ D ∈ (eligFinset G).powersetCard 3, trigIn G D =
      (trigFinset G).card * ((eligFinset G).card - 2) := by
  simp only [trigIn_eq, Finset.card_filter]
  rw [Finset.sum_comm]
  have hP : ∀ P ∈ trigFinset G,
      (∑ D ∈ (eligFinset G).powersetCard 3, if P ⊆ D then 1 else 0) =
        (eligFinset G).card - 2 := by
    intro P hP
    rw [← Finset.card_filter]
    obtain ⟨h1, h2⟩ := trig_subset_elig G hP
    exact card_supersets h1 h2
  rw [Finset.sum_congr rfl hP, Finset.sum_const, smul_eq_mul]

theorem trigFinset_eq : trigFinset G = triggersFinset G := by
  ext P
  rw [mem_triggersFinset, isTrigger_iff]
  constructor
  · intro hP
    obtain ⟨u, w, huw, rfl, ha, hdu, hdw⟩ := trig_mem_pair G hP
    exact ⟨u, w, huw, rfl, ha, by rw [ncard_neighborSet]; exact hdu,
      by rw [ncard_neighborSet]; exact hdw⟩
  · rintro ⟨u, w, huw, rfl, ha, hdu, hdw⟩
    rw [ncard_neighborSet] at hdu hdw
    unfold trigFinset TrigPair
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, Finset.card_pair huw⟩, u, by simp, w, by simp, huw, ha, hdu, hdw⟩

theorem card_eligFinset : ((eligFinset G).card : ℤ) = eligible G := by
  have h : eligFinset G = (isolatedOrLeafFinset G)ᶜ := by
    ext v
    simp only [eligFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      mem_isolatedOrLeafFinset]
    rw [← Set.ncard_le_one_iff_subsingleton, ncard_neighborSet]
    omega
  rw [h, Finset.card_compl]
  unfold eligible
  have := Finset.card_le_univ (isolatedOrLeafFinset G)
  push_cast [Nat.cast_sub this]
  ring

theorem triggers_eq_card : triggers G = ((trigFinset G).card : ℤ) := by
  rw [trigFinset_eq]; rfl

theorem cast_trig_mul :
    (((trigFinset G).card * ((eligFinset G).card - 2) : ℕ) : ℤ) =
      triggers G * (eligible G - 2) := by
  rw [triggers_eq_card, ← card_eligFinset]
  rcases (trigFinset G).eq_empty_or_nonempty with he | ⟨P, hP⟩
  · simp [he]
  · obtain ⟨h1, h2⟩ := trig_subset_elig G hP
    have := Finset.card_le_card h1
    push_cast [show 2 ≤ (eligFinset G).card by omega]
    ring

/-- **Third coefficient.** For a graph on `N ≥ 3` vertices, the coefficient of `x ^ (N - 3)` in
the flood polynomial is `C(el, 3) - tr (el - 2) + p + 2 κ - τ - π`, where `el` counts vertices of
degree at least two, `tr` counts triggers, and `p, κ, τ, π` count the four kinds of triples in
`tripleSignature`. -/
theorem coeff_card_sub_three (h3 : 3 ≤ Fintype.card V) :
    (floodPolynomial G).coeff (Fintype.card V - 3) =
      ((eligFinset G).card.choose 3 : ℤ) - triggers G * (eligible G - 2) + tripleSignature G := by
  rw [coeff_floodPolynomial_eq_floodCount, floodCount_card_sub_three G h3, Finset.card_filter]
  push_cast
  rw [Finset.sum_congr rfl (fun D hD => triple_identity G (Finset.mem_powersetCard.mp hD).2)]
  unfold tripleTerm tripleSignature tripleCount
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  have helig : (∑ D ∈ (Finset.univ : Finset V).powersetCard 3,
      (if Elig G D then 1 - (trigIn G D : ℤ) else 0)) =
      ((eligFinset G).card.choose 3 : ℤ) - triggers G * (eligible G - 2) := by
    rw [← Finset.sum_filter, filter_elig_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_powersetCard, ← cast_trig_mul, ← sum_trigIn]
    push_cast
    ring
  rw [helig]
  ring

theorem tripleSignature_eq_zero_of_card_lt (h : Fintype.card V < 3) : tripleSignature G = 0 := by
  have he : (Finset.univ : Finset V).powersetCard 3 = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ]; exact h)
  unfold tripleSignature tripleCount
  simp [he]

/-- **Question 6.1, positive form.** Graphs with equal flood polynomials have equal
`tripleSignature`, the signed count `p + 2 κ - τ - π` of three-vertex configurations. -/
theorem tripleSignature_eq_of_floodPolynomial_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h : floodPolynomial G = floodPolynomial H) : tripleSignature G = tripleSignature H := by
  have hcard : Fintype.card V = Fintype.card W := by
    have := congrArg Polynomial.natDegree h
    rwa [floodPolynomial_natDegree, floodPolynomial_natDegree] at this
  by_cases h3 : Fintype.card V < 3
  · rw [tripleSignature_eq_zero_of_card_lt G h3,
      tripleSignature_eq_zero_of_card_lt H (hcard ▸ h3)]
  push Not at h3
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hel : eligible G = eligible H := by
    rw [← reverse_coeff_one G, ← reverse_coeff_one H, h]
  have htr : triggers G = triggers H := by
    have hG := twice_reverse_coeff_two G (by omega)
    have hH := twice_reverse_coeff_two H (by omega)
    rw [h, hel] at hG
    linarith
  have hcG := coeff_card_sub_three G h3
  have hcH := coeff_card_sub_three H (hcard ▸ h3)
  have helc : (eligFinset G).card = (eligFinset H).card := by
    have := card_eligFinset G
    have := card_eligFinset H
    omega
  rw [h, hcard] at hcG
  rw [hcG, helc, htr, hel] at hcH
  linarith

end Assembly

end FloodPolynomial
