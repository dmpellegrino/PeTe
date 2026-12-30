import Upper67
noncomputable section
namespace Helson
open Real
open scoped ComplexConjugate

def spin68 (A B : ℂ) (ρ p : ℝ) := (‖A‖^2+ρ)^p * (conj A*B).im
def spinRate68 (A B C : ℂ) (ρ p : ℝ) :=
  (‖A‖^2+ρ)^p * (-‖B‖^2 + (conj A*B).re + (conj A*C).re) -
    2*p*(‖A‖^2+ρ)^(p-1)*(conj A*B).im^2

theorem spin_deriv68 (A B : ℝ → ℂ) (C : ℂ) (ρ p k : ℝ) (hp : 0 < ρ)
    (ha : HasDerivAt A (k*Complex.I*B 0) 0)
    (hb : HasDerivAt B (k*Complex.I*(B 0+C)) 0) :
    HasDerivAt (fun s => spin68 (A s) (B s) ρ p) (k*spinRate68 (A 0) (B 0) C ρ p) 0 := by
  have da : HasDerivAt (fun s => ‖A s‖^2) (-2*k*(conj (A 0)*B 0).im) 0 := by
    convert ha.norm_sq using 1
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply']
    change _ = 2 * (conj (A 0) * (k*Complex.I*B 0)).re
    simp [Complex.mul_re,Complex.mul_im]
    ring
  have ca : HasDerivAt (fun s => conj (A s)) (conj (k*Complex.I*B 0)) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 ha
  have db : HasDerivAt (fun s => (conj (A s)*B s).im)
      (k*(-‖B 0‖^2 + (conj (A 0)*B 0).re + (conj (A 0)*C).re)) 0 := by
    convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (ca.mul hb) using 1
    simp [Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
    ring
  convert ((da.add_const ρ).rpow_const (p := p)
    (Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) hp).ne')).mul db using 1
  unfold spinRate68
  ring
theorem spin_identity68 (A B C : ℂ) (r ρ t D : ℝ) (hp : 0 < ρ) (ht : 0 < t)
    (hB : ‖B‖^2 = t*D) :
    let U := ‖A‖^2 + ρ
    let H := (conj A*B).re
    2*r*((r/2-1)*U^(r/2-1-1)*(H/t)*H + U^(r/2-1)*((‖B‖^2 + H + (conj A*C).re)/(2*t))) =
      2*r*U^(r/2-2)*(ρ+r/2*‖A‖^2)*D + r/t*spinRate68 A B C ρ (r/2-1) := by
  have e : (conj A*B).im^2 = ‖A‖^2*‖B‖^2 - (conj A*B).re^2 := by
    rw [← mul_pow,← Complex.norm_conj A,← norm_mul,Complex.sq_norm,Complex.normSq_apply]
    ring
  dsimp only
  unfold spinRate68
  rw [e,hB,show r/2-1-1 = r/2-2 by ring,
    show (‖A‖^2+ρ)^(r/2-1) = (‖A‖^2+ρ)^(r/2-2)*(‖A‖^2+ρ) by
      rw [← Real.rpow_add_one (by positivity : ‖A‖^2+ρ ≠ 0)]
      ring_nf]
  field_simp
  ring
#print axioms spin_deriv68
#print axioms spin_identity68
end Helson
