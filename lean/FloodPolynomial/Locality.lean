import FloodPolynomial.ThirdCoefficient
import FloodPolynomial.CycleFactor

/-! # Coefficients are local counts

The coefficient of `x ^ (N - k)` counts the `k`-element dry sets whose complement floods
(`floodCount_card_sub`). Whether a set counts depends only on the graph induced on it and on
the degrees of its vertices capped at `k + 1` (`floodsCompl_local`). For graphs of maximum
degree at most two, a dry set counts exactly when it is an independent set of vertices of degree
two (`floodsCompl_iff_independent`), so the reversed flood polynomial of a cycle is its
independence polynomial (`floodCount_cycle_eq_indep`). -/

namespace FloodPolynomial

open SimpleGraph

section Locality

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The coefficient of `x ^ (N - k)` counts `k`-element sets whose complement floods. -/
theorem floodCount_card_sub (k : ℕ) (hk : k ≤ Fintype.card V) :
    floodCount G (Fintype.card V - k) =
      (((Finset.univ : Finset V).powersetCard k).filter (FloodsCompl G)).card := by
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

/-- A set given by an embedding of `Fin k` floods exactly when no nonempty part is stuck. -/
theorem floodsCompl_map_iff {k : ℕ} (f : Fin k ↪ V) :
    FloodsCompl G (Finset.univ.map f) ↔
      ∀ T : Finset (Fin k), T.Nonempty → ¬ Stuck G (T.map f) := by
  unfold FloodsCompl
  constructor
  · intro h T hT hst
    exact h (T.map f) (Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ _)))
      hT.map hst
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
    exact h T (Finset.map_nonempty.mp hne) hst

omit [Fintype V] [DecidableEq V] in
theorem card_filter_map_adj {k : ℕ} (f : Fin k ↪ V) (T : Finset (Fin k)) (i : Fin k) :
    ((T.map f).filter (G.Adj (f i))).card = (T.filter fun j => G.Adj (f i) (f j)).card := by
  rw [Finset.filter_map, Finset.card_map]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem card_filter_adj_lt {k : ℕ} (f : Fin k ↪ V) (T : Finset (Fin k)) (i : Fin k) :
    (T.filter fun j => G.Adj (f i) (f j)).card < k := by
  have hsub : T.filter (fun j => G.Adj (f i) (f j)) ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_erase]
    refine ⟨fun h => ?_, Finset.mem_univ _⟩
    subst h
    exact G.loopless.irrefl _ hj.2
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  have : 0 < k := Fin.pos i
  omega

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

theorem stuck_local {k : ℕ} (f : Fin k ↪ V) (g : Fin k ↪ W)
    (hadj : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj (g i) (g j))
    (hdeg : ∀ i, min (G.degree (f i)) (k + 1) = min (H.degree (g i)) (k + 1))
    (T : Finset (Fin k)) :
    Stuck G (T.map f) ↔ Stuck H (T.map g) := by
  unfold Stuck
  rw [Finset.forall_mem_map, Finset.forall_mem_map]
  apply forall_congr'; intro i; apply forall_congr'; intro _
  rw [card_compl_filter_adj, card_compl_filter_adj, card_filter_map_adj, card_filter_map_adj]
  have hfil : (T.filter fun j => G.Adj (f i) (f j)) = T.filter fun j => H.Adj (g i) (g j) :=
    Finset.filter_congr fun j _ => hadj i j
  rw [hfil]
  have hlt := card_filter_adj_lt H g T i
  have hd := hdeg i
  omega

/-- **Locality.** Whether the complement of a `k`-element set floods depends only on the graph
induced on the set and on the degrees of its vertices capped at `k + 1`. -/
theorem floodsCompl_local {k : ℕ} (f : Fin k ↪ V) (g : Fin k ↪ W)
    (hadj : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj (g i) (g j))
    (hdeg : ∀ i, min (G.degree (f i)) (k + 1) = min (H.degree (g i)) (k + 1)) :
    FloodsCompl G (Finset.univ.map f) ↔ FloodsCompl H (Finset.univ.map g) := by
  rw [floodsCompl_map_iff, floodsCompl_map_iff]
  apply forall_congr'; intro T
  rw [stuck_local G H f g hadj hdeg T]

end Locality

section MaxDegreeTwo

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a graph of maximum degree at most two, the complement of `D` floods exactly when `D` is
an independent set of vertices of degree two. -/
theorem floodsCompl_iff_independent (hmax : ∀ v, G.degree v ≤ 2) (D : Finset V) :
    FloodsCompl G D ↔ (∀ v ∈ D, G.degree v = 2) ∧ ∀ u ∈ D, ∀ v ∈ D, ¬ G.Adj u v := by
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · by_contra hne
      have hle : G.degree v ≤ 1 := by have := hmax v; omega
      apply h {v} (by simpa using hv) (Finset.singleton_nonempty v)
      intro w hw
      rw [Finset.mem_singleton] at hw
      subst hw
      rw [card_compl_filter_adj]
      omega
    · have hne : u ≠ v := G.ne_of_adj huv
      apply h {u, v} (by
        rw [Finset.mem_powerset]; intro w hw
        rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption) (Finset.insert_nonempty _ _)
      intro w hw
      rw [card_compl_filter_adj]
      have hpos : 0 < (({u, v} : Finset V).filter (G.Adj w)).card := by
        rw [Finset.card_pos]
        rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact ⟨v, by simp [huv]⟩
        · exact ⟨u, by simp [huv.symm]⟩
      have := hmax w
      omega
  · rintro ⟨hdeg, hind⟩ S hS hne hst
    rw [Finset.mem_powerset] at hS
    obtain ⟨v, hv⟩ := hne
    have h1 := hst v hv
    rw [card_compl_filter_adj, hdeg v (hS hv)] at h1
    have h0 : (S.filter (G.Adj v)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hw
      exact hind v (hS hv) w (hS hw)
    rw [h0, Finset.card_empty] at h1
    omega

/-- For maximum degree at most two, the coefficient of `x ^ (N - k)` is the number of
independent `k`-sets of vertices of degree two. -/
theorem floodCount_eq_indep (hmax : ∀ v, G.degree v ≤ 2) (k : ℕ) (hk : k ≤ Fintype.card V) :
    floodCount G (Fintype.card V - k) =
      (((Finset.univ : Finset V).powersetCard k).filter fun D =>
        (∀ v ∈ D, G.degree v = 2) ∧ ∀ u ∈ D, ∀ v ∈ D, ¬ G.Adj u v).card := by
  rw [floodCount_card_sub G k hk]
  congr 1
  exact Finset.filter_congr fun D _ => floodsCompl_iff_independent G hmax D

end MaxDegreeTwo

section Cycles

open scoped Classical

/-- The coefficient of `x ^ (n - k)` in the flood polynomial of `C_n` is the number of
independent `k`-sets of `C_n`: the reversed flood polynomial of a cycle is its independence
polynomial. -/
theorem floodCount_cycle_eq_indep {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (hk : k ≤ n) :
    floodCount (cycleGraph n) (n - k) =
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter fun D =>
        ∀ u ∈ D, ∀ v ∈ D, ¬ (cycleGraph n).Adj u v).card := by
  have hdeg : ∀ v : Fin n, (cycleGraph n).degree v = 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
    intro v
    convert cycleGraph_degree_three_le
  have h := floodCount_eq_indep (cycleGraph n) (fun v => (hdeg v).le) k (by simpa using hk)
  simp only [Fintype.card_fin] at h
  refine h.trans (congrArg Finset.card ?_)
  ext D
  simp [Finset.mem_filter, hdeg]

end Cycles

end FloodPolynomial
