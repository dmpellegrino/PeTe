import CorrelationDomain
import Ratio
import Overlap
import Escape
import MaxCenter
import CompactDensity

noncomputable section
namespace Helson
open MeasureTheory Finset
open scoped Real

variable {n : ℕ} {p : ℝ} {q : (Fin n → ℂ) → ℝ} {g : Fin n → ℂ → ℝ}

/-- The center and rank can be chosen simultaneously for all marginals. -/
theorem centers_and_rank (hp : 1 < p) (cg : ∀ j, Continuous (g j))
    (ng : ∀ j, ∫ z, g j z ∂bergman p = 1) :
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧
      (∀ j (z : ℂ), ‖z‖ ≤ 1 → diskV p z * recentered p (g j) (w j) z ≤ recentered p (g j) (w j) 0) ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (Real.log R)^4 := by
  choose w hw hm using fun j => exists_center hp (g j) (cg j).continuousOn (ng j)
  obtain ⟨R, ⟨hr, he⟩, _⟩ := disk_rank hw
  refine ⟨w, R, hw, ?_, hr, he⟩
  intro j z hz
  rw [diskV, recentered_weight p (g j) (hw j) hz, recentered_zero]
  exact hm j _ (phi_disk (hw j) hz)

def marginalLoss (p : ℝ) (g : Fin n → ℂ → ℝ) := ∑ j, diskDeficit p (g j)

theorem ratio_nonneg (hp : 1 < p) (hm : HasMarginals p q g)
    (mq : Measurable q) (hq : ∀ y, 0 ≤ q y) (nq : ∫ y, q y ∂bergmanLaw n p = 1)
    (mg : ∀ j, Measurable (g j)) (hg : ∀ j z, 0 ≤ g j z)
    (ik : Integrable (fun y => q y * Real.log (q y / tensorDensity g y)) (bergmanLaw n p)) :
    0 ≤ ∫ y, q y * Real.log (q y / tensorDensity g y) ∂bergmanLaw n p := by
  have nv := tensor_mass hp g (marginal_mass hm mq hq nq mg hg)
  have iq : Integrable q (bergmanLaw n p) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans nq)
  have iv : Integrable (tensorDensity g) (bergmanLaw n p) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans nv)
  have h := event_test q (tensorDensity g) iq iv nq nv (Filter.Eventually.of_forall hq)
    (Filter.Eventually.of_forall fun y => prod_nonneg fun j _ => hg j (y j))
    (tensor_ac hm mg mq) ik MeasurableSet.univ (le_refl (0:ℝ))
  simpa using h

def angularLoss (p : ℝ) (g : Fin n → ℂ → ℝ) (w : Fin n → ℂ) :=
  ∑ j, (errorL1 p (g j) (w j))^2/2

theorem overlap_and_correlation (hp : 1 < p) (hm : HasMarginals p q g)
    (cq : Continuous q) (hq : ∀ y, 0 ≤ q y) (nq : ∫ y, q y ∂bergmanLaw n p = 1)
    (cg : ∀ j, Continuous (g j)) (hg : ∀ j z, 0 ≤ g j z)
    (w : Fin n → ℂ) (hw : ∀ j, ‖w j‖ < 1)
    {R C L : ℝ} (hr : 1 ≤ R) (eq : scale (radii w) (diskK w) (1/R) = (Real.log R)^4)
    (hc : 0 ≤ C) (budget : angularLoss p g w ≤ C*L)
    (hd : marginalLoss p g - jointDeficit p q ≤ L)
    (B : ℝ → ℝ) (mb : Measurable B)
    (hz : ∀ s ∈ Set.Ioc (0:ℝ) 1, |B s|^2 ≤
      ∫ x, overlap (q ∘ Prod.fst) (exchangeEquiv n) x ∂paired (bergmanLaw n p) s) :
    Real.sqrt (cutoff R) * commonOverlap p (tensorDensity g) ≤ 80 * Real.exp (C*L) ∧
    (∫ s in (1/cutoff R)..1, |B s|/s) ≤ 5*(4*(L+C*L+1)/((1/80)*(1/(20*π))))^(1/4 : ℝ) := by
  have mg := fun j => (cg j).measurable
  have ng := marginal_mass hm cq.measurable hq nq mg hg
  have hk := ratio_bounded hp hm cq.measurable hq mg hg
    (joint_bdd hp cq) (fun j => disk_bdd hp (cg j))
  have kl := hk.2.le.trans hd
  have hl := (ratio_nonneg hp hm cq.measurable hq nq mg hg hk.1).trans kl
  refine ⟨common_overlap_bound hp g mg ng hg w hw budget hr eq, ?_⟩
  exact correlation_from_means hp q hq g mg ng hg w (fun j => errorL1 p (g j) (w j))
    hw B hc hl hr eq budget (correlation_domain hp hr q hq nq B mb hz) nq
    (tensor_ac hm mg cq.measurable) hk.1 kl
    (fun j => meanTest_proved hp (g j) (mg j) (ng j) (hw j)) hz

/-- From the one-variable estimates to the two sums in the escape bound. -/
theorem escape_and_angular (hp : 1 < p)
    (mg : ∀ j, Measurable (g j)) (ng : ∀ j, ∫ z, g j z ∂bergman p = 1)
    (hg : ∀ j z, 0 ≤ g j z) (w : Fin n → ℂ) (hw : ∀ j, ‖w j‖ < 1)
    {C : ℝ}
    (hs : ∀ j, Real.sqrt (recentered p (g j) (w j) 0) ≤
      ∫ z, Real.sqrt (recentered p (g j) (w j) z) ∂bergman p)
    (hd : ∀ j, 1-recentered p (g j) (w j) 0 ≤ C * diskDeficit p (recentered p (g j) (w j))) :
    angularLoss p g w ≤ (2*C)*marginalLoss p g ∧
    (∑ j, ∫ z in escapeSet p (g j) (w j) 4, g j z ∂bergman p) ≤ (4*C)*marginalLoss p g := by
  have he (j : Fin n) := hd j
  simp_rw [fun j => recentered_deficit hp (g j) (hw j)] at he
  unfold angularLoss marginalLoss
  rw [mul_sum, mul_sum]
  constructor
  · apply sum_le_sum
    intro j _
    have h := centered_L1 hp _ (recentered_meas p (mg j) (w j)) (recentered_nonneg p (hg j) (hw j))
      (recentered_mass hp (g j) (hw j) (ng j)) (hs j)
    unfold errorL1
    linarith only [he j, h]
  · apply sum_le_sum
    intro j _
    have h := escape_bound hp (g j) (mg j) (hg j) (ng j) (hw j) (hs j) (le_refl (4:ℝ))
    linarith only [he j, h]

#print axioms centers_and_rank
#print axioms ratio_nonneg
#print axioms overlap_and_correlation
#print axioms escape_and_angular
end Helson
