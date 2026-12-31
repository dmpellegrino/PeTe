import RosWeightedGeometricNetExistence
open Finset
namespace RosWeighted
noncomputable section
variable {D E : Type} [Fintype D] [NormedAddCommGroup E] [NormedSpace ℝ E]

def weightedMomentRoot (p : ℝ) (w : D → ℝ) (x : D → E) : ℝ :=
  (∑ d, w d * ‖x d‖^p)^(1/p)

theorem weightedMomentRoot_nonneg (p : ℝ) (w : D → ℝ) (hw : ∀ d, 0 ≤ w d) (x : D → E) :
    0 ≤ weightedMomentRoot p w x :=
  Real.rpow_nonneg (sum_nonneg fun d _ => mul_nonneg (hw d) (Real.rpow_nonneg (norm_nonneg _) _)) _

theorem weightedMomentRoot_smul (p : ℝ) (hp : 0 < p) (w : D → ℝ) (hw : ∀ d, 0 ≤ w d)
    (c : ℝ) (x : D → E) :
    weightedMomentRoot p w (c • x) = ‖c‖ * weightedMomentRoot p w x := by
  unfold weightedMomentRoot
  simp_rw [Pi.smul_apply,norm_smul,Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
  have he : ∑ d, w d*(‖c‖^p*‖x d‖^p) = ‖c‖^p*(∑ d, w d*‖x d‖^p) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    ring
  rw [he,Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (sum_nonneg fun d _ =>
      mul_nonneg (hw d) (Real.rpow_nonneg (norm_nonneg _) _)),
    ← Real.rpow_mul (norm_nonneg c), show p*(1/p)=1 by field_simp, Real.rpow_one]

theorem weightedMomentRoot_eq_unweighted (p : ℝ) (hp : 0 < p)
    (w : D → ℝ) (hw : ∀ d, 0 ≤ w d) (x : D → E) :
    weightedMomentRoot p w x = (∑ d, (w d^(1/p)*‖x d‖)^p)^(1/p) := by
  unfold weightedMomentRoot
  simp_rw [Real.mul_rpow (Real.rpow_nonneg (hw _) _) (norm_nonneg _),
    one_div, Real.rpow_inv_rpow (hw _) hp.ne']

theorem weightedMomentRoot_triangle (p : ℝ) (hp : 1 ≤ p) (w : D → ℝ) (hw : ∀ d, 0 ≤ w d)
    (x y : D → E) :
    weightedMomentRoot p w (x+y) ≤ weightedMomentRoot p w x+weightedMomentRoot p w y := by
  have hp0 : 0 < p := by linarith
  simp only [weightedMomentRoot_eq_unweighted p hp0 w hw]
  let a := fun d => w d^(1/p)*‖x d‖
  let b := fun d => w d^(1/p)*‖y d‖
  have ha : ∀ d, 0 ≤ a d := fun d => mul_nonneg (Real.rpow_nonneg (hw d) _) (norm_nonneg _)
  have hb : ∀ d, 0 ≤ b d := fun d => mul_nonneg (Real.rpow_nonneg (hw d) _) (norm_nonneg _)
  calc
    _ ≤ (∑ d, (a d+b d)^p)^(1/p) := by
      apply Real.rpow_le_rpow (sum_nonneg fun d _ => Real.rpow_nonneg
        (mul_nonneg (Real.rpow_nonneg (hw d) _) (norm_nonneg _)) _) _
        (by positivity)
      apply sum_le_sum
      intro d hd
      apply Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hw d) _) (norm_nonneg _)) _ hp0.le
      dsimp [a,b]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (hw d) _)
    _ ≤ _ := Real.Lp_add_le_of_nonneg univ hp (fun d _ => ha d) (fun d _ => hb d)

theorem weightedMomentRoot_eq_zero (p : ℝ) (hp : 0 < p) (w : D → ℝ) (hw : ∀ d, 0 < w d)
    (x : D → E) : weightedMomentRoot p w x = 0 ↔ x = 0 := by
  unfold weightedMomentRoot
  have hh : ∀ d : D, 0 ≤ w d*‖x d‖^p := fun d =>
    mul_nonneg (hw d).le (Real.rpow_nonneg (norm_nonneg _) _)
  rw [Real.rpow_eq_zero (sum_nonneg fun d _ => hh d) (one_div_ne_zero hp.ne')]
  constructor
  · intro hx
    funext d
    have h := (sum_eq_zero_iff_of_nonneg fun d _ => hh d).mp hx d (mem_univ d)
    have h' := (mul_eq_zero.mp h).resolve_left (hw d).ne'
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp.ne').mp h')
  · intro h
    subst x
    simp [Real.zero_rpow hp.ne']

#print axioms weightedMomentRoot_triangle
#print axioms weightedMomentRoot_eq_zero
end
end RosWeighted
