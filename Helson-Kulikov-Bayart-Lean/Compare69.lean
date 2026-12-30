import Scale68
noncomputable section
namespace Helson
open Real MvPolynomial Finset Filter Topology
variable {n m k : ℕ} {a : ℝ}

theorem squarefree_part69 (P : MvPolynomial (Fin n) ℂ)
    (h : ∀ s : Finset (Fin n), s.card = m → coeff (index67 s) P = (m.factorial : ℂ))
    (ha : 1 ≤ a) :
    (n.choose m : ℝ) * ((m.factorial:ℝ)^2 / a^m) ≤
      ∑ j ∈ P.support, coeffMass64 (a-1) P j := by
  have hc : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have e := kwapien_mass67 n m hc (a-1)
  rw [Complex.norm_natCast,show 1+(a-1) = a by ring] at e
  rw [← e]
  let Q := kwapien67 n m (m.factorial : ℂ)
  have he (j) (hj : j ∈ Q.support) : coeff j Q = coeff j P := by
    rw [MvPolynomial.mem_support_iff] at hj
    unfold Q at *
    rw [kwapien_coeff67] at hj ⊢
    split
    · rename_i hj'
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hj'
      exact (h s (mem_powersetCard.mp hs).2).symm
    · simp_all
  trans ∑ j ∈ Q.support, coeffMass64 (a-1) P j
  · exact le_of_eq (sum_congr rfl fun j hj => by unfold coeffMass64; rw [he j hj])
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    rw [MvPolynomial.mem_support_iff,← he j hj]
    exact MvPolynomial.mem_support_iff.mp hj
  intro j _ _
  apply div_nonneg (sq_nonneg _)
  apply prod_nonneg
  intro i _
  unfold b
  have hw := sub_nonneg.mpr ha
  exact prod_nonneg fun _ _ => by positivity

theorem normalized_mass69 (hn : 0 < n) (m : ℕ) (a : ℝ) :
    (∑ j ∈ (normalized67 n m).support, coeffMass64 (a-1) (normalized67 n m) j) =
      (n.choose m : ℝ) * ((m.factorial:ℝ)^2 / a^m) / (n:ℝ)^m := by
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
  have hc : 0 < (m.factorial:ℝ) / √((n:ℝ)^m) := by positivity
  unfold normalized67
  rw [kwapien_mass67 n m (Complex.ofReal_ne_zero.mpr hc.ne'),Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hc,div_pow,Real.sq_sqrt (by positivity),
    show 1+(a-1) = a by ring]
  ring

theorem moment_factor69 (n m : ℕ) (hk : 0 < k) :
    ((k.factorial:ℝ)*(n:ℝ)^k)^((m:ℝ)/k) =
      (k.factorial:ℝ)^((m:ℝ)/k)*(n:ℝ)^m := by
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity),
    mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),Real.rpow_natCast]
#print axioms squarefree_part69
#print axioms normalized_mass69
#print axioms moment_factor69
end Helson
