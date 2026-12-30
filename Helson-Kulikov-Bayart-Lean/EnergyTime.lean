import SmallChange
import AngleParameter
noncomputable section
namespace Helson
open MeasureTheory Real Set MvPolynomial
variable {n : ℕ} {p κ : ℝ}

def energyTime (p : ℝ) (B : (Fin n → ℂ) → ℂ) (t : ℝ) := spinEnergy p (exp (-t)) B

theorem energy_meas (hp : 1 < p) {B : (Fin n → ℂ) → ℂ} (mb : Measurable B) :
    Measurable (energyTime p B) := by
  letI := bergman_law_probability n hp
  have cs : Continuous (fun x : PairSpace n => spin x.2 x.1) := by unfold spin; fun_prop
  have md : Measurable (spinDiff B) :=
    ((mb.comp measurable_fst).sub (mb.comp cs.measurable)).norm.pow_const 2
  let F := fun (v : ℝ × (Fin n → ℂ)) (u : Fin n → ℝ) => ENNReal.ofReal (spinDiff B (v.2,u))
  have mf : Measurable F.uncurry :=
    md.ennreal_ofReal.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have mh := angle_parameter (fun v => exp (-v.1)) (by fun_prop) (fun _ => exp_pos _) F mf
  let H := fun (t : ℝ) (y : Fin n → ℂ) => ∫⁻ u, F (t,y) u ∂angleLaw n (exp (-t))
  have mH : Measurable H.uncurry := mh
  have eq : energyTime p B = fun t =>
      (∫⁻ y, H t y ∂bergmanLaw n p).toReal / 2 := by
    funext t
    letI := angle_law_probability n (exp_pos (-t))
    unfold energyTime spinEnergy paired
    rw [integral_eq_lintegral_of_nonneg_ae (f := spinDiff B) (Filter.Eventually.of_forall fun x => sq_nonneg _)
      md.aestronglyMeasurable,lintegral_prod (fun x => ENNReal.ofReal (spinDiff B x)) md.ennreal_ofReal.aemeasurable]
  rw [eq]
  exact mH.lintegral_prod_right.ennreal_toReal.div_const _

theorem energy_time_integrable (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (T : ℝ) : IntegrableOn (energyTime p (mazurPoly κ P)) (Ici T) := by
  have hκ : 0 < 2-2/κ := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < κ)).mpr (by linarith))
  let C := exp (-(exp (-T))) * (2-2/κ)
  have hc : 0 < C := by unfold C; positivity
  apply ((small_change hp hk P hn T).1.div_const C).mono'
    (energy_meas hp (mazur_meas κ P)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hE : 0 ≤ energyTime p (mazurPoly κ P) t :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  rw [Real.norm_of_nonneg hE,le_div_iff₀ hc,mul_comm]
  unfold C
  rw [mul_assoc]
  apply mul_le_mul _ (energy_reverse hp hk hu (exp_pos (-t)) P hn)
    (mul_nonneg hκ.le hE) (exp_pos _).le
  exact exp_le_exp.mpr (neg_le_neg (exp_le_exp.mpr (neg_le_neg ht)))

theorem small_energy (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (T : ℝ) :
    (∫ s in Ioc 0 (exp (-T)), logIntegrand p κ P s) ≤
      (2/κ)*(∫ t in Ici T, energyTime p (mazurPoly κ P) t) := by
  obtain ⟨hi,he⟩ := small_change hp hk P hn T
  rw [he,← integral_const_mul]
  apply integral_mono hi ((energy_time_integrable hp hk hu P hn T).const_mul _)
  intro t
  have h := mazur_energy hp hk hu (exp_pos (-t)) P hn
  exact (mul_le_of_le_one_left h.1 (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))).trans h.2

#print axioms energy_meas
#print axioms energy_time_integrable
#print axioms small_energy
end Helson
