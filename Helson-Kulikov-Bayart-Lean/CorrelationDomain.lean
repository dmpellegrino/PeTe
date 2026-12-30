import Means

noncomputable section
namespace Helson
open MeasureTheory

theorem overlap_le_one {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) (q : X → ℝ) (hq : ∀ x, 0 ≤ q x)
    (nq : ∫ x, q x ∂μ = 1) : (∫ x, overlap q T x ∂μ) ≤ 1 := by
  have iq : Integrable q μ := by
    by_contra h
    rw [integral_undef h] at nq
    norm_num at nq
  have it := (hT.integrable_comp iq.aestronglyMeasurable).mpr iq
  have nt : (∫ x, (q ∘ T) x ∂μ) = 1 := (hT.integral_comp' q).trans nq
  have hle : overlap q T ≤ (fun x => (q x + (q ∘ T) x)/2) := by
    intro x
    dsimp [overlap]
    nlinarith [Real.sq_sqrt (hq x), Real.sq_sqrt (hq (T x)),
      sq_nonneg (Real.sqrt (q x)-Real.sqrt (q (T x)))]
  have hh := integral_mono (overlap_integrable hT q iq hq) ((iq.add it).div_const 2) hle
  simp only [Pi.add_apply] at hh
  rw [integral_div, integral_add iq it, nq, nt] at hh
  linarith

theorem correlation_domain {n : ℕ} {p R : ℝ} (hp : 1 < p) (hr : 1 ≤ R)
    (q : (Fin n → ℂ) → ℝ) (hq : ∀ y, 0 ≤ q y) (nq : ∫ y, q y ∂bergmanLaw n p = 1)
    (B : ℝ → ℝ) (mb : Measurable B)
    (hz : ∀ s ∈ Set.Ioc (0:ℝ) 1, |B s|^2 ≤
      ∫ x, overlap (q ∘ Prod.fst) (exchangeEquiv n) x ∂paired (bergmanLaw n p) s) :
    IntervalIntegrable (fun s => |B s|/s) volume (1/cutoff R) 1 := by
  letI := bergman_law_probability n hp
  have hcut : 1 ≤ cutoff R :=
    one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hr)))
  have hc : 0 < cutoff R := zero_lt_one.trans_le hcut
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (div_le_self zero_le_one hcut)]
  have hi : IntegrableOn (fun _ : ℝ => cutoff R) (Set.Icc (1/cutoff R) 1) volume :=
    continuous_const.integrableOn_Icc
  apply hi.mono' (mb.abs.div measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hs0 : 0 < s := (one_div_pos.mpr hc).trans_le hs.1
  have hb : |B s|^2 ≤ 1 := (hz s ⟨hs0,hs.2⟩).trans
    (overlap_le_one (bergman_exchange hp hs0) (q ∘ Prod.fst) (fun x => hq x.1)
      ((paired_integral (bergmanLaw n p) hs0 q).trans nq))
  rw [Real.norm_eq_abs, id_eq, abs_of_nonneg (div_nonneg (abs_nonneg _) hs0.le)]
  exact (div_le_div_of_nonneg_right (show |B s| ≤ 1 by nlinarith) hs0.le).trans
    ((one_div_le_one_div_of_le (one_div_pos.mpr hc) hs.1).trans_eq (by simp))

#print axioms overlap_le_one
#print axioms correlation_domain
end Helson
