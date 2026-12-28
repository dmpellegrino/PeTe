import RosWeightedEndpointDefect
open Finset
namespace RosWeighted
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : Type} [Fintype I]

def endpointPower (p : ℝ) (x : I → E) : ℝ := ∑ i, ‖x i‖^p

theorem endpointPower_nonneg (p : ℝ) (x : I → E) : 0 ≤ endpointPower p x :=
  sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _

theorem endpoint_vector_defect (p : ℝ) (hp : 2 < p) (x y : I → E) :
    (2^(p/2)-2)*(∑ i, min (‖x i‖^p) (‖y i‖^p)) ≤
      (endpointPower p (x+y)+endpointPower p (x-y))/2
        -endpointPower p x-endpointPower p y := by
  unfold endpointPower
  rw [mul_sum,← sum_add_distrib,sum_div,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_le_sum fun i _ => endpoint_scalar_defect p hp.le (x i) (y i)

theorem endpoint_clarkson (p : ℝ) (hp : 2 < p) (x y : I → E) :
    endpointPower p x+endpointPower p y ≤
      (endpointPower p (x+y)+endpointPower p (x-y))/2 := by
  have h := endpoint_vector_defect p hp x y
  have hcoef : 0 ≤ (2:ℝ)^(p/2)-2 := by
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show 1 ≤ p/2 by linarith)
    rw [Real.rpow_one] at h2
    linarith
  have hmin : 0 ≤ ∑ i, min (‖x i‖^p) (‖y i‖^p) :=
    sum_nonneg fun i _ => le_min (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  linarith [mul_nonneg hcoef hmin]

/-- The sparse estimate follows from a complementary unit vector whenever
the two mixed inputs have pth powers at most 1+e. -/
theorem endpoint_sparse_upper (p η e : ℝ) (hp : 2 < p)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (he : 0 ≤ e)
    (x y : I → E) (hx : 1 ≤ endpointPower p x) (hy : 1 ≤ endpointPower p y)
    (hplus : endpointPower p (x+y) ≤ (2+η)*(1+e))
    (hminus : endpointPower p (x-y) ≤ (2+η)*(1+e)) :
    1 ≤ endpointPower p x ∧ endpointPower p x ≤ 1+η+3*e := by
  have h := endpoint_clarkson p hp x y
  constructor
  · exact hx
  · nlinarith [mul_le_mul_of_nonneg_right hη1 he]

/-- A pair of unit vectors with small pth power of both mixed vectors
forces the universal lower distortion estimate. -/
theorem endpoint_universal_lower (p K e : ℝ) (hp : 2 < p)
    (x y : I → E) (hx : 1 ≤ endpointPower p x) (hy : 1 ≤ endpointPower p y)
    (hplus : endpointPower p (x+y) ≤ K*(1+e))
    (hminus : endpointPower p (x-y) ≤ K*(1+e)) :
    2 ≤ K*(1+e) := by
  linarith [endpoint_clarkson p hp x y]

/-- The sparse estimates on two disjoint vectors bound the coordinate
defect. It is enough to take one coordinate of the sum of scalar defects. -/
theorem endpoint_coordinate_defect [DecidableEq I] (p A : ℝ) (hp : 2 < p)
    (x y : I → E) (j : I) (hx : 1 ≤ endpointPower p x)
    (hy : 1 ≤ endpointPower p y)
    (hplus : endpointPower p (x+y) ≤ 2*(1+A))
    (hminus : endpointPower p (x-y) ≤ 2*(1+A)) :
    (2^(p/2)-2)*min (‖x j‖^p) (‖y j‖^p) ≤ 2*A := by
  have h := endpoint_vector_defect p hp x y
  have hcoef : 0 ≤ (2:ℝ)^(p/2)-2 := by
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show 1 ≤ p/2 by linarith)
    rw [Real.rpow_one] at h2
    linarith
  have hpoint : min (‖x j‖^p) (‖y j‖^p) ≤ ∑ i, min (‖x i‖^p) (‖y i‖^p) :=
    single_le_sum (fun i _ => le_min (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)) (mem_univ j)
  have hbound := (mul_le_mul_of_nonneg_left hpoint hcoef).trans h
  linarith

#print axioms endpoint_vector_defect
#print axioms endpoint_clarkson
#print axioms endpoint_sparse_upper
#print axioms endpoint_coordinate_defect
end
end RosWeighted
