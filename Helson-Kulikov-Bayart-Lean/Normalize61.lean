import Average60
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n : ℕ} {p κ Z : ℝ}

def normPoly61 (κ Z : ℝ) (P : MvPolynomial (Fin n) ℂ) :=
  if 0 < Z then C ((Z ^ (-1/κ) : ℝ) : ℂ) * P else 1

theorem factor61 (hk : 1 < κ) (hz : 0 < Z) :
    ‖((Z ^ (-1/κ) : ℝ) : ℂ)‖ ^ κ = Z⁻¹ := by
  rw [Complex.norm_real,Real.norm_of_nonneg (rpow_pos_of_pos hz _).le,
    ← rpow_mul hz.le,div_mul_cancel₀ _ (show κ ≠ 0 by linarith),rpow_neg_one]

theorem normPoly61_density (hk : 1 < κ) (hz : 0 < Z)
    (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :
    polynomialDensity κ (normPoly61 κ Z P) y = polynomialDensity κ P y / Z := by
  rw [polynomialDensity,normPoly61,if_pos hz,map_mul,eval_C,norm_mul,
    mul_rpow (norm_nonneg _) (norm_nonneg _),factor61 hk hz,polynomialDensity,div_eq_inv_mul]

theorem normPoly61_mass (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = Z) :
    ∫ y, polynomialDensity κ (normPoly61 κ Z P) y ∂bergmanLaw n p = 1 := by
  letI := bergman_law_probability n hp
  by_cases hz : 0 < Z
  · simp_rw [normPoly61_density hk hz P]
    rw [integral_div,hn,div_self hz.ne']
  simp [normPoly61,if_neg hz,polynomialDensity]

theorem logScale61 {c : ℂ} (hc : c ≠ 0) (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :
    eval y (logMultiplier (C c * P)) = c * eval y (logMultiplier P) := by
  have he : (C c * P).support = P.support := by
    ext a
    simp [MvPolynomial.mem_support_iff,coeff_C_mul,hc]
  rw [logMultiplier,logMultiplier,symbol_eval,symbol_eval,he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [eval_monomial,eval_monomial,coeff_C_mul]
  ring

theorem dualScale61 (hk : 1 < κ) (c u v : ℂ) :
    powerDual κ (c*u)*(c*v) = ((‖c‖^κ : ℝ) : ℂ)*(powerDual κ u*v) := by
  have hs : powerDual κ c*c = ((‖c‖^κ : ℝ) : ℂ) := by
    rw [powerDual,map_mul,Complex.conj_ofReal,mul_assoc,Complex.conj_mul',
      ← Complex.ofReal_pow,← Complex.ofReal_mul,← Real.rpow_two,
      ← Real.rpow_add' (norm_nonneg _) (by linarith : κ-2+2 ≠ 0)]
    ring_nf
  have he : powerDual κ (c*u) = powerDual κ c * powerDual κ u := by
    simp only [powerDual,norm_mul,mul_rpow (norm_nonneg _) (norm_nonneg _),
      Complex.ofReal_mul,map_mul]
    ring
  rw [he,← hs]
  ring

theorem normPoly61_logPair (p : ℝ) (hk : 1 < κ) (hz : 0 < Z)
    (P : MvPolynomial (Fin n) ℂ) :
    Z * logPair p κ (normPoly61 κ Z P) = logPair p κ P := by
  have hc : ((Z ^ (-1/κ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rpow_pos_of_pos hz _).ne'
  unfold logPair normPoly61
  simp_rw [if_pos hz,logScale61 hc,map_mul,eval_C,dualScale61 hk,factor61 hk hz]
  rw [integral_const_mul,Complex.re_ofReal_mul,← mul_assoc,mul_inv_cancel₀ hz.ne',one_mul]

theorem scaled_multiplier61 (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = Z) (hz : 0 < Z) :
    let Q := normPoly61 κ Z P
    logPair p κ P ≤ Z * (2*orbitGain p (polynomialDensity κ Q) +
      multiplierConstant*log (exp 1/(p-1)) +
      multiplierConstant/(p-1)^2*marginalLoss p (polynomialMarginal p κ Q)) := by
  intro Q
  exact (normPoly61_logPair p (hp.trans_le hk) hz P).symm.trans_le
    (mul_le_mul_of_nonneg_left (fixed_multiplier hp hk hu Q
      (normPoly61_mass hp (hp.trans_le hk) P hn)) hz.le)

#print axioms scaled_multiplier61
end Helson
