import RosWeightedEntropyCount
open Finset
namespace RosWeighted
noncomputable section

def phaseProjection (z : ℂ) (q : Fin 4) : ℝ :=
  ![z.re,-z.re,z.im,-z.im] q

theorem phaseProjection_avg (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∑ q : Fin 4, Real.exp (phaseProjection z q))/4 ≤ 1+‖z‖^2 := by
  have hx := (Complex.abs_re_le_norm z).trans hz
  have hy := (Complex.abs_im_le_norm z).trans hz
  have h := phase_mgf_four z.re z.im hx hy
  rw [Fin.sum_univ_four]
  simp [phaseProjection]
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith

theorem phaseProjection_select (z : ℂ) (t : ℝ) (ht : 0 ≤ t) (hz : 2*t < ‖z‖) :
    ∃ q : Fin 4, t < phaseProjection z q := by
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [phaseProjection] at h0 h1 h2 h3
  have hx : |z.re| ≤ t := abs_le.mpr ⟨by linarith, h0⟩
  have hy : |z.im| ≤ t := abs_le.mpr ⟨by linarith, h2⟩
  have hxx := mul_self_le_mul_self (abs_nonneg _) hx
  have hyy := mul_self_le_mul_self (abs_nonneg _) hy
  have hnorm : ‖z‖^2 = z.re*z.re+z.im*z.im := by
    rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith [sq_abs z.re,sq_abs z.im,norm_nonneg z,sq_nonneg t]

/-- Finite exponential Markov inequality for uniform counting measure. -/
theorem finite_exp_markov {Q : Type} [Fintype Q] [Nonempty Q]
    (f : Q → ℝ) (t K : ℝ)
    (h : (∑ q, Real.exp (f q))/(Fintype.card Q:ℝ) ≤ Real.exp K) :
    (((univ.filter fun q : Q => t ≤ f q).card:ℝ)/(Fintype.card Q:ℝ)) ≤
      Real.exp (K-t) := by
  classical
  have hc : (0:ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hf : ((univ.filter fun q : Q => t ≤ f q).card:ℝ)*Real.exp t ≤
      ∑ q : Q, Real.exp (f q) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum (fun q hq => Real.exp_le_exp.mpr (mem_filter.mp hq).2)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ => (Real.exp_pos _).le))
  rw [Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos t)).mpr
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hf hc.le).trans h

#print axioms phaseProjection_avg
#print axioms phaseProjection_select
#print axioms finite_exp_markov
end
end RosWeighted
