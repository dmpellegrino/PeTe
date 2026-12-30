import TorusEnergy
noncomputable section
namespace Helson
open MeasureTheory Real UnitAddTorus AddCircle
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ} {s : ℝ}
def anglePoint (t : ℝ) : UnitAddCircle := ↑(t/(2*π))
def angleVector (t : Fin n → ℝ) : UnitAddTorus (Fin n) := fun j => anglePoint (t j)

theorem angle_char (k : ℤ) (t : ℝ) :
    fourier k (anglePoint t) = Complex.exp (k*(t*Complex.I)) := by
  rw [anglePoint,fourier_coe_apply,Complex.ofReal_one,div_one,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 1
  have h : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp
  ring

theorem angle_char_nat (hs : 0 < s) (k : ℕ) :
    (∫ t, fourier (k:ℤ) (anglePoint t) ∂angleMeasure s) = (exp (-s*|(k:ℝ)|) : ℂ) := by
  have h := poisson_reproduce hs (fun z => z^k) (by apply DifferentiableOn.diffContOnCl; fun_prop)
  simp_rw [angle_char,Int.cast_natCast,Complex.exp_nat_mul]
  rw [h,abs_of_nonneg (Nat.cast_nonneg _),mul_comm (-s),Real.exp_nat_mul,Complex.ofReal_pow]

theorem angle_char_int (hs : 0 < s) (k : ℤ) :
    (∫ t, fourier k (anglePoint t) ∂angleMeasure s) = (exp (-s*|(k:ℝ)|) : ℂ) := by
  rcases Int.eq_nat_or_neg k with ⟨m,rfl|rfl⟩
  · simpa using angle_char_nat hs m
  · simp_rw [fourier_neg]
    rw [integral_conj,angle_char_nat hs]
    rw [Complex.conj_ofReal,Int.cast_neg,Int.cast_natCast,abs_neg]

theorem mode_symbol (hs : 0 < s) (k : Mode n) :
    (∫ t, mFourier k (angleVector t) ∂angleLaw n s) =
      (exp (-s*∑ j, |(k j : ℝ)|) : ℂ) := by
  have h : (∫ t, mFourier k (angleVector t) ∂angleLaw n s) =
      ∏ j, ∫ t, fourier (k j) (anglePoint t) ∂angleMeasure s := by
    letI := angle_probability hs
    letI : MeasureSpace ℝ := ⟨angleMeasure s⟩
    haveI : SigmaFinite (volume : Measure ℝ) := inferInstanceAs (SigmaFinite (angleMeasure s))
    exact integral_fin_nat_prod_eq_prod (E := fun _ : Fin n => ℝ)
      (fun j t => fourier (k j) (anglePoint t))
  rw [h,Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ => angle_char_int hs _

#print axioms mode_symbol

theorem mode_norm (k : Mode n) (x : UnitAddTorus (Fin n)) : ‖mFourier k x‖ = 1 := by
  simp only [mFourier,ContinuousMap.coe_mk,fourier_apply,norm_prod,Circle.norm_coe,
    Finset.prod_const_one]

theorem mode_cont (k : Mode n) : Continuous (fun t => mFourier k (angleVector t)) := by
  simp only [mFourier,ContinuousMap.coe_mk,angleVector,angle_char]
  fun_prop

theorem mode_gap (k : Mode n) (x : UnitAddTorus (Fin n)) :
    ‖1-mFourier k x‖^2 = 2-2*(mFourier k x).re := by
  have h := mode_norm k x
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,one_mul,Complex.conj_re,
    Complex.normSq_eq_norm_sq,h]
  ring

theorem mode_avg (hs : 0 < s) (k : Mode n) :
    (∫ t, ‖1-mFourier k (angleVector t)‖^2 ∂angleLaw n s) = 2*jointDamping s k := by
  letI := angle_law_probability n hs
  have hi : Integrable (fun t => mFourier k (angleVector t)) (angleLaw n s) :=
    (integrable_const (1:ℝ)).mono' (mode_cont k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (mode_norm k _).le)
  have hr : (∫ t, (mFourier k (angleVector t)).re ∂angleLaw n s) =
      exp (-s*∑ j, |(k j : ℝ)|) := by
    refine (integral_re hi).trans ?_
    rw [mode_symbol hs]; rfl
  simp_rw [mode_gap]
  have hir : Integrable (fun t => (mFourier k (angleVector t)).re) (angleLaw n s) := hi.re
  rw [integral_sub (integrable_const _) (hir.const_mul _),integral_const_mul,hr]
  simp [jointDamping,Measure.real]
  ring

#print axioms mode_avg
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory Real UnitAddTorus AddCircle
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {n : ℕ}
abbrev Phase (n : ℕ) := UnitAddTorus (Fin n)
abbrev torusLp (f : C(Phase n,ℂ)) : AngleL2 n := f.toLp 2 volume ℂ

theorem phase_add (k : Mode n) (x a : Phase n) :
    mFourier k (x+a) = mFourier k x * mFourier k a := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,
    zsmul_add,toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

theorem mode_translate (f : C(Phase n,ℂ)) (k : Mode n) (a : Phase n) :
    mFourierCoeff (fun x => f (x+a)) k = mFourier k a * mFourierCoeff f k := by
  unfold mFourierCoeff
  rw [← integral_add_right_eq_self (fun x => mFourier (-k) x • f x) a,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [phase_add,mFourier_neg (x := a),smul_eq_mul,smul_eq_mul]
  have he : mFourier k a * conj (mFourier k a) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,mode_norm]
    norm_num
  linear_combination -(mFourier (-k) x * f (x+a)) * he

theorem continuous_parseval (f : C(Phase n,ℂ)) :
    HasSum (fun k : Mode n => ‖mFourierCoeff f k‖^2) (∫ x, ‖f x‖^2) := by
  have h := hasSum_sq_mFourierCoeff (d := Fin n) (torusLp f)
  simp_rw [torusLp,mFourierCoeff_toLp] at h
  have he : (∫ x, ‖torusLp f x‖^2) = ∫ x, ‖f x‖^2 := by
    apply integral_congr_ae
    filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℂ) volume] with x hx
    rw [torusLp,hx]
  exact he ▸ h

theorem shift_parseval (f : C(Phase n,ℂ)) (a : Phase n) :
    HasSum (fun k : Mode n => ‖1-mFourier k a‖^2*‖mFourierCoeff f k‖^2)
      (∫ x, ‖f x - f (x+a)‖^2) := by
  let g : C(Phase n,ℂ) := ⟨fun x => f (x+a),by fun_prop⟩
  refine (continuous_parseval (f-g)).congr_fun ?_
  intro k
  have he : mFourierCoeff (f-g) k = mFourierCoeff f k - mFourierCoeff g k := by
    rw [← mFourierCoeff_toLp,← mFourierCoeff_toLp f,← mFourierCoeff_toLp g,
      ← mFourierBasis_repr,← mFourierBasis_repr,← mFourierBasis_repr]
    simp only [map_sub]
    rfl
  rw [he,show mFourierCoeff g k = _ from mode_translate f k a,← one_sub_mul,norm_mul,mul_pow]

#print axioms shift_parseval
end Helson
