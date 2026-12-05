import FloodPolynomial.Classification

/-! # Cycle factors

The cycle analogue of Question 6.2 has only the trivial answer: for `m, n ≥ 3` the flood
polynomial of `C_n` is the flood polynomial of `C_m` times that of a graph `H` only when `n = m`
and `H` is empty. -/

namespace FloodPolynomial

open Polynomial SimpleGraph Papers.arxiv_2504_04233
open scoped Classical

private theorem cycle_degree {k : ℕ} (hk : 3 ≤ k) (v : Fin k) : (cycleGraph k).degree v = 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  exact cycleGraph_degree_three_le

private theorem cycle_ncard {k : ℕ} (hk : 3 ≤ k) (v : Fin k) :
    ((cycleGraph k).neighborSet v).ncard = 2 := by
  rw [ncard_neighborSet]
  convert cycle_degree hk v

theorem eligible_cycle {k : ℕ} (hk : 3 ≤ k) : eligible (cycleGraph k) = k := by
  have he : isolatedOrLeafFinset (cycleGraph k) = ∅ := by
    ext v
    simp only [mem_isolatedOrLeafFinset, Finset.notMem_empty, iff_false]
    rw [← Set.ncard_le_one_iff_subsingleton, cycle_ncard hk]
    omega
  unfold eligible
  rw [he]
  simp

theorem triggers_cycle {k : ℕ} (hk : 3 ≤ k) : triggers (cycleGraph k) = k := by
  have hT : triggerGraph (cycleGraph k) = cycleGraph k := by
    ext u v
    simp only [triggerGraph, cycle_ncard hk, and_true]
  have hsum := (triggerGraph (cycleGraph k)).sum_degrees_eq_twice_card_edges
  rw [← card_triggersFinset_eq_card_edgeFinset] at hsum
  have hdeg : ∀ v, (triggerGraph (cycleGraph k)).degree v = 2 := by
    intro v
    rw [← cycle_degree hk v]
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset, hT]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  unfold triggers
  omega

theorem order_of_cycle_factor {m n d : ℕ} (H : SimpleGraph (Fin d))
    (h : FloodPolynomial.floodPolynomial (cycleGraph n) =
      FloodPolynomial.floodPolynomial (cycleGraph m) * FloodPolynomial.floodPolynomial H) :
    n = m + d := by
  have nonzero {W : Type} [Fintype W] (G : SimpleGraph W) :
      FloodPolynomial.floodPolynomial G ≠ 0 := by
    intro he
    have hc := floodPolynomial_coeff_card G
    simp [he] at hc
  have hdegree := congrArg Polynomial.natDegree h
  rw [natDegree_mul (nonzero _) (nonzero _)] at hdegree
  simpa only [floodPolynomial_natDegree, Fintype.card_fin] using hdegree

/-- **Cycle factors.** For `m, n ≥ 3` and a graph `H` on `Fin d`, the flood polynomial of `C_n`
equals that of `C_m` times that of `H` exactly when `n = m` and `H` is empty. -/
theorem cycleFactor_characterization {m n d : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (H : SimpleGraph (Fin d)) :
    FloodPolynomial.floodPolynomial (cycleGraph n) =
        FloodPolynomial.floodPolynomial (cycleGraph m) * FloodPolynomial.floodPolynomial H ↔
      n = m ∧ d = 0 := by
  constructor
  · intro h
    have hnd := order_of_cycle_factor H h
    rcases (by omega : d = 0 ∨ d = 1 ∨ 2 ≤ d) with hd | hd | hd
    · exact ⟨by omega, hd⟩
    · exfalso
      subst hd
      haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hX : FloodPolynomial.floodPolynomial H = X := by
        rw [floodPolynomial_eq_source, floodPolynomial_of_unique]
      rw [hX] at h
      have h1 := reverse_coeff_one (cycleGraph n)
      rw [h, reverse_mul_X, reverse_coeff_one, eligible_cycle hm, eligible_cycle hn] at h1
      omega
    · exfalso
      have hca : 2 ≤ Fintype.card (Fin m) := by simp; omega
      have hcb : 2 ≤ Fintype.card (Fin d) := by simp; omega
      have hcc : 2 ≤ Fintype.card (Fin n) := by simp; omega
      obtain ⟨-, htr⟩ := counts_of_floodPolynomial_product (cycleGraph m) H (cycleGraph n)
        hca hcb hcc h
      rw [triggers_cycle hn, triggers_cycle hm] at htr
      have hreg : ∀ v, (H.neighborSet v).ncard = 2 := by
        apply two_regular_of_trigger_count H
        have : ((triggersFinset H).card : ℤ) = (Fintype.card (Fin d) : ℤ) := by
          change triggers H = _
          simp only [Fintype.card_fin]
          omega
        exact_mod_cast this
      obtain ⟨ks, hks3, -, ⟨e⟩⟩ := exists_sorted_cycleUnion H hreg
      have hdk : d = ks.sum := by
        have := Fintype.card_congr e.toEquiv
        simpa using this.symm
      have hpoly : FloodPolynomial.floodPolynomial H = cyclePolynomialProduct ks := by
        rw [floodPolynomial_eq_source, ← Papers.arxiv_2504_04233.iso_floodPolynomial_eq e,
          cycleUnion_sourcePolynomial]
        rfl
      rw [hpoly, floodPolynomial_eq_source, floodPolynomial_eq_source] at h
      have heq := cycle_cycle_equation hm hn ks hks3 (by omega) h
      exact one_add_mul_cycleFactors_ne ks (fun k hk => by have := hks3 k hk; omega)
        (by omega) (by omega) heq
  · rintro ⟨rfl, rfl⟩
    haveI : IsEmpty (Fin 0) := inferInstance
    rw [floodPolynomial_eq_source H, Papers.arxiv_2504_04233.floodPolynomial_of_isEmpty, mul_one]

end FloodPolynomial
