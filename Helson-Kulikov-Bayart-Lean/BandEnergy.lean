import BandFlux

noncomputable section
namespace Helson
open MeasureTheory Filter Topology
open scoped Real
variable {p a b r : ℝ} {u : ℂ → ℝ} {γ : ℝ → ℝ}

theorem bandField_bound (hp : 1 < p) (h : DiskPotential p u)
    (hb : 0 < b) (hc : ContDiff ℝ 1 γ)
    (hg : ∀ x, 0 ≤ γ x ∧ γ x ≤ b-a)
    (hd : ∀ x, 0 ≤ deriv γ x ∧ deriv γ x ≤ 1)
    (hl : ∀ x, x ≤ a → γ x = 0) (hh : ∀ x, b ≤ x → γ x = r)
    {z : ℂ} (hz : ‖z‖ < 1) :
    planeEnergy (diskExt (fun w => γ (u w))) z ≤
      b * ((fderiv ℝ (bandField u γ 1) z 1 + fderiv ℝ (bandField u γ Complex.I) z Complex.I) +
      (4*π*p * (b-a)) * (if a ≤ u z then tauWeight z else 0)) := by
  have hs : -(γ (u z) * planeLap (fun w => Real.log (u w)) z) ≤
      (4*π*p * (b-a)) * (if a ≤ u z then tauWeight z else 0) := by
    split
    · have h1 := mul_le_mul_of_nonneg_left (h.lower z hz) (hg (u z)).1
      have h2 := mul_le_mul_of_nonneg_right (hg (u z)).2
        (show 0 ≤ 4*π*p*tauWeight z by unfold tauWeight; have := zero_lt_one.trans hp; positivity)
      linarith only [h1,h2]
    · rename_i he
      rw [hl _ (le_of_not_ge he), zero_mul, neg_zero, mul_zero]
  unfold planeLap at hs
  unfold planeEnergy
  apply (add_le_add (bandField_dir h hc hd hh hb hz 1)
    (bandField_dir h hc hd hh hb hz Complex.I)).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hs]) hb.le

/-- Integration by parts without a regularity assumption on the two level sets. -/
theorem band_energy (hp : 1 < p) (h : DiskPotential p u)
    (ha : 0 < a) (hab : a < b) (hc : ContDiff ℝ 1 γ)
    (hg : ∀ x, 0 ≤ γ x ∧ γ x ≤ b-a)
    (hd : ∀ x, 0 ≤ deriv γ x ∧ deriv γ x ≤ 1)
    (hl : ∀ x, x ≤ a → γ x = 0) (hh : ∀ x, b ≤ x → γ x = r)
    (hi : Integrable (fun z => if a ≤ u z then tauWeight z else 0) diskArea) :
    (∫ z, planeEnergy (diskExt (fun w => γ (u w))) z ∂diskArea) ≤
      b * (4*π*p * (b-a) * closedTail u a) := by
  have hs := diskExt_data (F := fun z => γ (u z)) h.cont h.boundary ha
    (fun z hz => hl _ hz) (fun _ hz => ramp_regular h hc hz)
  obtain ⟨i₁,h₁⟩ := bandField_flux h ha hc hl 1
  obtain ⟨i₂,h₂⟩ := bandField_flux h ha hc hl Complex.I
  have hm := integral_mono_ae (planeEnergy_integrable hs.1)
    (((i₁.add i₂).add (hi.const_mul (4*π*p * (b-a)))).const_mul b)
    (in_disk_area.mono fun z hz => bandField_bound hp h (ha.trans hab) hc hg hd hl hh hz)
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul, integral_add (i₁.add'' i₂) (hi.const_mul _),
    integral_add i₁ i₂, h₁, h₂, zero_add, zero_add, integral_const_mul] at hm
  exact hm

#print axioms bandField_bound
#print axioms band_energy
end Helson
