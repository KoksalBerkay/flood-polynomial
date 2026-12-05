import FloodPolynomial.PathCoefficients
import FloodPolynomial.TriggerGraph

namespace FloodPolynomial

open SimpleGraph Papers.arxiv_2504_04233

/-- Forward graph step of the classification: if `m ≥ 3` and `P_n` has a cofactor `H` of order
at least two, then `H` is two-regular.  The trigger counts of `P_n` and `P_m` differ by exactly the
order of `H`. -/
theorem two_regular_of_path_factor {m n d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    (H : SimpleGraph (Fin d))
    (h : FloodPolynomial.floodPolynomial (pathGraph n) =
      FloodPolynomial.floodPolynomial (pathGraph m) * FloodPolynomial.floodPolynomial H) :
    ∀ v, (H.neighborSet v).ncard = 2 := by
  have hnd := order_of_path_factor H h
  have hca : 2 ≤ Fintype.card (Fin m) := by simp; omega
  have hcb : 2 ≤ Fintype.card (Fin d) := by simp; omega
  have hcc : 2 ≤ Fintype.card (Fin n) := by simp; omega
  obtain ⟨-, htr⟩ := counts_of_floodPolynomial_product (pathGraph m) H (pathGraph n)
    hca hcb hcc h
  rw [triggers_path n (by omega), triggers_path m hm] at htr
  apply two_regular_of_trigger_count H
  have : ((triggersFinset H).card : ℤ) = (Fintype.card (Fin d) : ℤ) := by
    change triggers H = _
    simp only [Fintype.card_fin]
    omega
  exact_mod_cast this

end FloodPolynomial
