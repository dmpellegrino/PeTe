import Weighted64
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial AddCircle Set
attribute [local instance] Real.fact_zero_lt_one
variable {n m : ℕ} {r : ℝ}

def unit64 (t : UnitAddCircle) := fourier 1 t

theorem norm_unit64 (t : UnitAddCircle) : ‖unit64 t‖ = 1 := by
  rw [unit64,fourier_apply]
  exact Circle.norm_coe _

theorem scalar_haar64 : MeasurePreserving unit64 haarAddCircle (Measure.map dir64 (bergman 2)) := by
  letI := bergman_probability (by norm_num : (1:ℝ) < 2)
  have mu : Measurable unit64 := (fourier 1).continuous.measurable
  refine ⟨mu,?_⟩
  ext s hs
  rw [Measure.map_apply mu hs,Measure.map_apply dir_meas64 hs]
  let f := s.indicator (fun _ => (1:ℝ))
  have mf : Measurable f := measurable_const.indicator hs
  let F := fun z t => f (unit64 t * dir64 z)
  have hi : Integrable (Function.uncurry F) ((bergman 2).prod haarAddCircle) := by
    have hm : Measurable (Function.uncurry F) := mf.comp
      ((mu.comp measurable_snd).mul (dir_meas64.comp measurable_fst))
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards with x
    simp only [Function.uncurry,F,f,Set.indicator]
    split <;> simp
  have h := integral_integral_swap (f := F) hi
  have he (z) : (∫ t, F z t ∂haarAddCircle) = ∫ t, f (unit64 t) ∂haarAddCircle := by
    let u := anglePoint (dir64 z).arg
    have e : unit64 u = dir64 z := by
      have a := Complex.norm_mul_exp_arg_mul_I (dir64 z)
      rw [norm_dir64,Complex.ofReal_one,one_mul] at a
      simpa [unit64,u,angle_char] using
        (angle_char 1 (dir64 z).arg).trans (by simpa using a)
    refine Eq.trans ?_ (integral_add_right_eq_self (fun t => f (unit64 t)) u)
    apply integral_congr_ae
    filter_upwards with t
    unfold F
    rw [← e]
    simp only [unit64,fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]
  have he' (t) : (∫ z, F z t ∂bergman 2) = ∫ z, f (dir64 z) ∂bergman 2 := by
    have e : dir64 (unit64 t) = unit64 t := by
      have nz : unit64 t ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_unit64]; norm_num)
      simp [dir64,nz,norm_unit64]
    simpa only [e] using dir_mean64 2 (unit64 t) f mf
  simp_rw [he,he'] at h
  have hf {X : Type} (g : X → ℂ) :
      (fun z => f (g z)) = (g ⁻¹' s).indicator (fun _ => (1:ℝ)) := by
    funext z
    by_cases hz : g z ∈ s <;> simp [f,hz]
  rw [hf unit64,hf dir64, integral_indicator (mu hs), integral_indicator (dir_meas64 hs)] at h
  simp only [integral_const,setIntegral_const,measureReal_def,measure_univ,
    ENNReal.toReal_one,one_smul,smul_eq_mul,mul_one,one_mul,Measure.restrict_apply_univ] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

def haarMass64 (r : ℝ) (P : MvPolynomial (Fin n) ℂ) :=
  ∫ x : Fin n → UnitAddCircle, ‖eval (fun i => unit64 (x i)) P‖^r
    ∂Measure.pi (fun _ => haarAddCircle)

theorem haar_mass64 (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) :
    torusMass64 r P = haarMass64 r P := by
  letI := bergman_probability (by norm_num : (1:ℝ) < 2)
  have ht := measurePreserving_pi (fun _ : Fin n => haarAddCircle)
    (fun _ => Measure.map dir64 (bergman 2)) (f := fun _ => unit64) (fun _ => scalar_haar64)
  have c : Continuous (polynomialDensity r P) :=
    P.continuous_eval.norm.rpow_const (fun _ => Or.inr (zero_lt_one.trans_le hr).le)
  have h := integral_map ht.measurable.aemeasurable
    (c.aestronglyMeasurable (μ := Measure.map (fun x i => unit64 (x i))
      (Measure.pi (fun _ : Fin n => haarAddCircle))))
  rw [ht.map_eq] at h
  exact h

theorem path_lemma64 (hr : 1 ≤ r) (hu : r < 2) (P : MvPolynomial (Fin n) ℂ)
    (hm : P.IsHomogeneous m) :
    weightedSum64 (2/r-1) P ≤ exp (2*multiplierConstant) * (haarMass64 r P)^(2/r) := by
  rw [← haar_mass64 hr]
  exact weighted_path64 hr hu P hm

#print axioms path_lemma64

def upperConstant64 : ℝ :=
  (2 + exp (2*multiplierConstant)) / min (1/2 : ℝ) (exp (-2*loss sampleConstant63))

theorem upper_of_large64 (hr : 1 ≤ r) (hu : r < 2) (hm0 : 0 < m)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m)
    (hv : largeMass64 (2/r-1) m P ≤ 2/r * (haarMass64 r P)^(2/r)) :
    (∑ j ∈ P.support, coeffMass64 (2/r-1) P j) ≤
      upperConstant64 * (haarMass64 r P)^(2/r) / (m:ℝ)^((2/r-1)/2) := by
  have h := reduction64 hr hu hm0 P hm
  dsimp only at h
  rw [haar_mass64 hr] at h
  have hn : 0 ≤ haarMass64 r P := integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
  have ha := hv.trans (mul_le_mul_of_nonneg_right (div_le_self (by norm_num : (0:ℝ) ≤ 2) hr)
    (rpow_nonneg hn _))
  refine h.trans ((div_le_div_of_nonneg_right (add_le_add ha le_rfl) (by positivity)).trans_eq ?_)
  unfold upperConstant64
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms upper_of_large64
end Helson
