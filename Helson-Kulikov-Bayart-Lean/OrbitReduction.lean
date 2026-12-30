import OrbitKL
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {n : ℕ} {p : ℝ} {q r W h : (Fin n → ℂ) → ℝ}

def scaleGap (a : ℝ) (r : (Fin n → ℂ) → ℝ) (y : Fin n → ℂ) :=
  max 0 (a-log (orbitTest r y))

theorem scaleGap_int (hp : 1 < p) (cq : Continuous q) (cr : Continuous r) (a : ℝ) :
    Integrable (fun y => q y * scaleGap a r y) (bergmanLaw n p) := by
  have hi := (joint_cont_integrable hp cq).norm.mul_const (max 0 a)
  apply hi.mono' (cq.measurable.mul (measurable_const.max
    (measurable_const.sub (test_meas cr).log))).aestronglyMeasurable
  filter_upwards with y
  rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ max 0 (a-log (orbitTest r y)) from le_max_left _ _)]
  exact mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (sub_le_self _ (log_nonneg (test_one r y)))) (norm_nonneg _)

theorem orbit_reduction (hp : 1 < p) (cq : Continuous q) (hq : ∀ y, 0 ≤ q y)
    (nq : ∫ y, q y ∂bergmanLaw n p = 1) (cr : Continuous r)
    (iw : Integrable (fun y => q y*W y) (bergmanLaw n p))
    (ih : Integrable (fun y => h y*orbitMean q y) (bergmanLaw n p))
    (hh : ∀ y, orbitTest r y ≤ h y) (a : ℝ)
    {D : (Fin n → ℂ) → ℝ} (id' : Integrable (fun y => q y*D y) (bergmanLaw n p))
    (hd : ∀ᵐ y ∂bergmanLaw n p, W y ≤ max a (log (h y)) + D y) :
    (∫ y, q y*W y ∂bergmanLaw n p) ≤
      orbitGain p q + log (∫ y, h y*orbitMean q y ∂bergmanLaw n p) +
      (∫ y, q y*scaleGap a r y ∂bergmanLaw n p) + ∫ y, q y*D y ∂bergmanLaw n p := by
  let Z := ∫ y, h y*orbitMean q y ∂bergmanLaw n p
  have h1 (y) := (test_one r y).trans (hh y)
  have hz : 0 < Z := by
    have he := integral_mono (joint_cont_integrable hp (orbit_cont_mean cq)) ih
      (fun y => le_mul_of_one_le_left (orbit_nonneg hq y) (h1 y))
    rw [orbit_mass hp cq hq,nq] at he
    exact zero_lt_one.trans_le he
  obtain ⟨ik,ek⟩ := orbit_entropy hp cq hq
  have iq := joint_cont_integrable hp cq
  have ig := scaleGap_int hp cq cr a
  have H := integral_mono_ae iw
    (((((ik.add (iq.const_mul (log Z))).add (ih.div_const Z)).sub iq).add ig).add id') (by
      filter_upwards [hd] with y hy
      have h0 := zero_lt_one.trans_le (test_one r y)
      have hlog := log_le_log h0 (hh y)
      have hmax : max a (log (h y)) ≤ log (h y)+scaleGap a r y := by
        unfold scaleGap
        exact max_le (by linarith [le_max_right (0:ℝ) (a-log (orbitTest r y))])
          (le_add_of_nonneg_right (le_max_left _ _))
      have e := mul_le_mul_of_nonneg_left (hy.trans (add_le_add hmax le_rfl)) (hq y)
      have j := dv_point (hq y) (orbit_nonneg hq y) (orbit_pos cq hq y) (h0.trans_le (hh y)) hz
      simp only [Pi.add_apply,Pi.sub_apply,Pi.div_apply] 
      linarith only [e,j])
  simp only [Pi.add_apply,Pi.sub_apply,Pi.div_apply] at H
  have iz := iq.const_mul (log Z)
  have it := ih.div_const Z
  rw [integral_add _ id',integral_add _ ig,integral_sub _ iq,integral_add _ it,
    integral_add ik iz,integral_const_mul,integral_div,nq,ek] at H
  · change _ ≤ _ + _ + Z/Z - 1 + _ + _ at H
    rw [div_self hz.ne'] at H
    unfold Z at H
    linarith
  all_goals repeat' first | assumption | exact iq.neg | apply Integrable.add | apply Integrable.sub

#print axioms orbit_reduction

theorem escapeW_majorant {R b d : ℝ} {g : Fin n → ℂ → ℝ} {w y : Fin n → ℂ}
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hdepth : ∀ j, y j ∈ escapeSet p (g j) (w j) 4 → radialDepth (y j) ≤ b+d)
    (hrank : ∀ j, y j ∉ escapeSet p (g j) (w j) 4 → R < diskK w j →
      clockRank (log (diskK w j)) ≤ b+d) :
    escapeW p R g w y ≤ max (log (cutoff R)/2) b + d := by
  classical
  unfold escapeW floorMax
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simpa using (le_add_of_le_of_nonneg (le_max_left (log (cutoff R)/2) b) hd)
  | @insert j s hj ih =>
    rw [Finset.fold_insert hj]
    refine max_le (le_trans ?_ (add_le_add (le_max_right _ b) (le_refl d))) ih
    unfold escapeValue
    split
    · exact hdepth j ‹_›
    · split
      · exact hrank j ‹_› ‹_›
      · exact add_nonneg hb hd

#print axioms escapeW_majorant
end Helson
