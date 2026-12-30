import Empty60
import Entropy60
import ErrorBound60
import PartBound60
import Loss60
import Scalar60
import Energy60
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n m : ℕ} {p κ : ℝ}

def multiplierConstant := scalarConst60 + energyConst60

theorem multiplierConstant_pos : 0 < multiplierConstant := by
  have hs := stability_pos (by norm_num : (1:ℝ) ≤ 1632)
  exact add_pos (by unfold scalarConst60; positivity) energyConst60_pos

theorem fixed_multiplier (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    logPair p κ P ≤ 2*orbitGain p (polynomialDensity κ P) +
      multiplierConstant*log (exp 1/(p-1)) +
      multiplierConstant/(p-1)^2*marginalLoss p (polynomialMarginal p κ P) := by
  have hl := loss60 hp hk hu P hn
  have he := sub_pos.mpr hp
  have h0 := log_nonpos he.le (show p-1 ≤ 1 by linarith)
  rw [log_div (exp_pos _).ne' he.ne',log_exp]
  cases n with
  | zero =>
    obtain ⟨h,g⟩ := empty60 hp (hp.trans_le hk) P
    rw [h,g,mul_zero,zero_add]
    have hc := multiplierConstant_pos
    have ht : 0 < 1-log (p-1) := by linarith
    positivity
  | succ n =>
    obtain ⟨w,R,hw,hc,hr,heq,h⟩ := polynomial_energy_bound hp hk hu P hn
    have hs := scalar60 (I := orbitGain p (polynomialDensity κ P)) hp (hk.trans hu) hl
      (part_log_bound hp hk hu P hn hw hc hr heq)
      (error_mass_bound hp hk hu P hn hw hc hr heq)
    have ht := energy60 hp hk hu hl
    refine h.trans ((add_le_add hs ht).trans ?_)
    unfold multiplierConstant
    simp only [div_eq_mul_inv]
    linarith only [mul_nonpos_of_nonneg_of_nonpos energyConst60_pos.le h0]


theorem homogeneous_multiplier (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    log (1+m) ≤ 2*orbitGain p (polynomialDensity κ P) +
      multiplierConstant*log (exp 1/(p-1)) +
      multiplierConstant/(p-1)^2*marginalLoss p (polynomialMarginal p κ P) := by
  rw [← homogeneous_log_pair hp (hp.trans_le hk) P hm hn]
  exact fixed_multiplier hp hk hu P hn

#print axioms fixed_multiplier
#print axioms homogeneous_multiplier
end Helson
