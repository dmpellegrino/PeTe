import SumTransfer
noncomputable section
namespace Helson
open Real MeasureTheory
variable {n : ℕ} {p R : ℝ} {g : Fin n → ℂ → ℝ} {w : Fin n → ℂ}
    {q : (Fin n → ℂ) → ℝ}

def partMass (p R : ℝ) (q : (Fin n → ℂ) → ℝ) (g : Fin n → ℂ → ℝ) (w : Fin n → ℂ) :=
  ∑ j, ∫ z, coordDensity p (orbitMean q) j z * parts p R g w j z ∂bergman p

def errorMass (p R : ℝ) (g : Fin n → ℂ → ℝ) (w : Fin n → ℂ) :=
  ∑ j, ∫ z, g j z * costs p R g w j z ∂bergman p

theorem integrated_test (hp : 1 < p) (hr : 1 ≤ R) (hw : ∀ j, ‖w j‖ < 1)
    (cq : Continuous q) (hq : ∀ y, 0 ≤ q y) (nq : ∫ y, q y ∂bergmanLaw n p = 1)
    (hm : HasMarginals p q g) (cg : ∀ j, Continuous (g j)) (hg : ∀ j z, 0 ≤ g j z)
    (iw : Integrable (fun y => q y * escapeW p R g w y) (bergmanLaw n p))
    (ip : ∀ j, Integrable (fun z => coordDensity p (orbitMean q) j z * parts p R g w j z) (bergman p))
    (ic : ∀ j, Integrable (fun z => g j z * costs p R g w j z) (bergman p)) :
    (∫ y, q y * escapeW p R g w y ∂bergmanLaw n p) ≤
      orbitGain p q + log (2 + partMass p R q g w) +
      (∫ y, q y * scaleGap (log (cutoff R)/2) (tensorDensity g) y ∂bergmanLaw n p) +
      errorMass p R g w := by
  have cr : Continuous (tensorDensity g) :=
    continuous_finset_prod _ (fun j _ => (cg j).comp (continuous_apply j))
  have cm := orbit_cont_mean cq
  have hn := (orbit_mass hp cq hq).trans nq
  have mg := fun j => (cg j).measurable
  have ha := coord_marginal hp _ cm (orbit_nonneg hq) hn
  have na : ∀ j z, 0 ≤ coordDensity p (orbitMean q) j z :=
    fun j z => integral_nonneg fun _ => orbit_nonneg hq _
  obtain ⟨it,et⟩ := test_mean hp cq hq nq cr
  obtain ⟨ia,ea⟩ := coord_transfer ha cm.measurable (orbit_nonneg hq)
    (fun j => (slice_continuous hp _ cm j).measurable) na _ (parts_meas p R mg w) ip
  obtain ⟨id',ed⟩ := coord_transfer hm cq.measurable hq mg hg _ (costs_meas p R mg w) ic
  have he : (fun y => fullTest p R g w y * orbitMean q y) =
      (fun y => orbitTest (tensorDensity g) y * orbitMean q y + orbitMean q y * coordSum (parts p R g w) y) := by
    funext y
    unfold fullTest
    ring
  have ih : Integrable (fun y => fullTest p R g w y * orbitMean q y) (bergmanLaw n p) := by
    rw [he]
    exact it.add ia
  have hz := integral_mono (joint_cont_integrable hp cm) ih (fun y =>
    le_mul_of_one_le_left (orbit_nonneg hq y) ((test_one _ _).trans (full_ge y)))
  rw [hn] at hz
  have hl : (∫ y, fullTest p R g w y * orbitMean q y ∂bergmanLaw n p) ≤ 2 + partMass p R q g w := by
    rw [he,integral_add it ia,ea]
    exact add_le_add et le_rfl
  have h := orbit_reduction hp cq hq nq cr iw ih full_ge (log (cutoff R)/2) id' (by
    filter_upwards [interior_ae n hp] with y hy
    exact full_bound hr hw hg hy)
  rw [ed] at h
  exact h.trans (add_le_add (add_le_add (add_le_add le_rfl
    (log_le_log (zero_lt_one.trans_le hz) hl)) le_rfl) le_rfl)

#print axioms integrated_test
end Helson
