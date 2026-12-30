import LogTail
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Set Real
variable {n : ℕ} {p κ : ℝ}

theorem log_bridge (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in Ioc a b, logIntegrand p κ P s) ≤ 2*log (b/a) := by
  have hi := (log_representation hp hk P hn).1
  have hj : IntegrableOn (fun s : ℝ => 1/s) (Ioc a b) :=
    ((continuousOn_const.div continuousOn_id (fun s hs => (ha.trans_le hs.1).ne') :
      ContinuousOn (fun s : ℝ => 1/s) (Icc a b)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h0 : 0 ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h => (not_lt.mpr h.1) ha
  rw [← integral_one_div h0,intervalIntegral.integral_of_le hab,← integral_const_mul]
  apply setIntegral_mono_on (hi.mono_set fun _ h => ha.trans h.1) (hj.const_mul 2) measurableSet_Ioc
  intro s hs
  have h := ha.trans hs.1
  apply (log_majorant h P (poisson_unit hp hk hu P hn h)).1.trans
  change _ ≤ 2*(1/s)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith)) (by norm_num)) h.le

def rotationError (L : ℝ) :=
  5*(4*(L+2*stabilityConstant 1632*L+1)/((1/80)*(1/(20*π))))^(1/4 : ℝ)

theorem log_cut (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let K := stabilityConstant 1632
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (log R)^4 ∧
      (∑ j, ∫ z in escapeSet p (g j) (w j) 4, g j z ∂bergman p) ≤ (4*K)*L ∧
      √(cutoff R) * commonOverlap p (tensorDensity g) ≤ 80 * exp (2*K*L) ∧
      ∀ H : ℝ, 0 ≤ H →
        logPair p κ P ≤ (∫ s in Ioc 0 (exp (-(H+log (cutoff R)))), logIntegrand p κ P s) +
          log (cutoff R) + 2*H + rotationError L + 2*exp (-1) := by
  obtain ⟨w,R,hw,hc,hr,he,hf,ho,ht⟩ := disk_rotation hp hpk hu P hn
  refine ⟨w,R,hw,hc,hr,he,hf,ho,?_⟩
  intro H hH
  have hk := hp.trans_le hpk
  have hcut : 1 ≤ cutoff R :=
    one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ (le_add_of_nonneg_right (log_nonneg hr)))
  have hpos := zero_lt_one.trans_le hcut
  let a := exp (-(H+log (cutoff R)))
  have ha : 0 < a := exp_pos _
  have hab : a ≤ 1/cutoff R := by
    rw [← log_le_log_iff ha (one_div_pos.mpr hpos),log_div one_ne_zero hpos.ne',log_one]
    unfold a
    rw [log_exp]
    linarith
  have hB := log_bridge hp hk hu P hn ha hab
  have hlog : log ((1/cutoff R)/a) = H := by
    rw [log_div (one_div_pos.mpr hpos).ne' ha.ne',log_div one_ne_zero hpos.ne',log_one]
    unfold a
    rw [log_exp]
    ring
  rw [hlog] at hB
  have hT := log_tail hp hk hu P hn hr
  obtain ⟨hi,hrep⟩ := log_representation hp hk P hn
  rw [hrep,log_split ha.le hi,log_split hab (hi.mono_set (Ioi_subset_Ioi ha.le))]
  unfold rotationError
  dsimp only [a] at hB ⊢
  linarith only [hB,hT,ht]

#print axioms log_cut
end Helson
