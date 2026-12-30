import Direction64
import Compact64
noncomputable section
namespace Helson
open Real MeasureTheory MvPolynomial
variable {n : ℕ} {r p : ℝ}

def phase64 (y : Fin n → ℂ) := fun i => dir64 (y i)

def torus64 (n : ℕ) :=
  Measure.pi (fun _ : Fin n => Measure.map dir64 (bergman 2))

def torusMass64 (r : ℝ) (P : MvPolynomial (Fin n) ℂ) :=
  ∫ y, polynomialDensity r P y ∂torus64 n

theorem dist_dir64 (z : ℂ) (hz : ‖z‖ < 1) : dist z (dir64 z) = 1-‖z‖ := by
  by_cases he : z = 0
  · simp [he,dir64]
  have h : (‖z‖ : ℂ) * dir64 z = z := by
    rw [dir64,if_neg he,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr he)),one_mul]
  rw [dist_comm,dist_eq_norm,show dir64 z - z = ((1-‖z‖ : ℝ) : ℂ)*dir64 z by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,h,one_mul],
    norm_mul,norm_dir64,mul_one,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hz.le)]

theorem phase_preserving64 (n : ℕ) (hp : 1 < p) :
    MeasurePreserving phase64 (bergmanLaw n p) (torus64 n) := by
  letI := bergman_probability (show (1:ℝ) < 2 by norm_num)
  exact measurePreserving_pi (fun _ : Fin n => bergman p)
    (fun _ => Measure.map dir64 (bergman 2)) (f := fun _ => dir64) (fun _ => direction64 hp)

theorem phase_int64 (hp : 1 < p) (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) :
    Integrable (fun y => polynomialDensity r P (phase64 y)) (bergmanLaw n p) ∧
    (∫ y, polynomialDensity r P (phase64 y) ∂bergmanLaw n p) = torusMass64 r P := by
  letI := bergman_law_probability n hp
  have h := phase_preserving64 n hp
  have c : Continuous (polynomialDensity r P) :=
    P.continuous_eval.norm.rpow_const (fun _ => Or.inr (zero_le_one.trans hr))
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : Fin n → ℂ) 1).bddAbove_image c.norm.continuousOn
  constructor
  · apply (integrable_const K).mono' (c.measurable.comp h.measurable).aestronglyMeasurable
    filter_upwards with y
    apply hK
    refine ⟨phase64 y,?_,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (norm_dir64 _).le
  have he := integral_map (μ := bergmanLaw n p) h.measurable.aemeasurable c.aestronglyMeasurable
  rw [h.map_eq] at he
  exact he.symm

#print axioms phase_int64
#print axioms dist_dir64
end Helson
