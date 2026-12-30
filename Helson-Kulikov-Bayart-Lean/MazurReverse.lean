import MazurEnergy
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
open scoped ComplexConjugate
variable {n : ℕ} {p κ s : ℝ}

theorem mazur_reverse {κ : ℝ} (hk : 1 < κ) (hu : κ ≤ 2) (z w : ℂ) :
    (2-2/κ)*‖mazur κ z - mazur κ w‖^2 ≤
      ((powerDual κ z - powerDual κ w)*(z-w)).re := by
  have hp : 0 < κ := by linarith
  have h : (z * conj w).re ≤ ‖z‖*‖w‖ := by
    simpa only [norm_mul,RCLike.norm_conj] using
      Complex.re_le_norm (z * conj w)
  have hg := mazur_gap hk hu (norm_nonneg z) (norm_nonneg w)
  have ht : 0 ≤ 2/κ-1 := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith))
  have he := abs_norm_sub_norm_le (mazur κ z) (mazur κ w)
  rw [mazur_norm,mazur_norm] at he
  have hd := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hd
  have hb := (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
    (hg.trans (mul_le_mul_of_nonneg_left hd ht))
  rw [mazur_identity]
  linarith only [hb]

theorem energy_reverse (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2) (hs : 0 < s)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    (2-2/κ)*spinEnergy p s (mazurPoly κ P) ≤ 1-(poissonPair p κ P s).re := by
  have ib : Integrable (fun y => ‖mazurPoly κ P y‖^2) (bergmanLaw n p) := by
    simp only [mazurPoly,mazur_norm_sq hk]
    exact joint_cont_integrable hp (polynomial_cont hk P)
  have hi := spin_integrable_sq hp hs (mazur_meas κ P) ib
  obtain ⟨hj,he⟩ := dual_drop hp hk hs P hn
  have hT := bergman_exchange (n := n) hp hs
  have ht := (hT.integrable_comp hj.aestronglyMeasurable).mpr hj
  have h := integral_mono (hi.const_mul (2-2/κ)) (hj.add ht) (by
    intro x
    change _ ≤ dualDrop κ P x + dualDrop κ P (exchangeEquiv n x)
    rw [dual_symm hk]
    exact mazur_reverse hk hu _ _)
  simp only [Pi.add_apply,Pi.mul_apply] at h
  rw [integral_add hj ht,Function.comp_def,hT.integral_comp' (dualDrop κ P),he,integral_const_mul] at h
  unfold spinEnergy
  linarith only [h]

#print axioms energy_reverse
end Helson
