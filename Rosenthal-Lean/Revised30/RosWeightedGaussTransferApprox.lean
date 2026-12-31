import RosWeightedGaussTransferOsc
open Finset
namespace RosWeighted
noncomputable section

def clippedSquarePower (p H x : ℝ) : ℝ := (min x (H^2))^(p/2)

theorem clippedSquarePower_norm {E : Type} [SeminormedAddCommGroup E] (p H : ℝ)
    (hH : 0 ≤ H) (z : E) :
    clippedSquarePower p H (‖z‖^2) = truncatedNormPower p H z := by
  unfold clippedSquarePower truncatedNormPower
  have hmin : min (‖z‖^2) (H^2) = (min ‖z‖ H)^2 := by
    rcases le_total ‖z‖ H with h | h
    · rw [min_eq_left h,min_eq_left (pow_le_pow_left₀ (norm_nonneg _) h _)]
    · rw [min_eq_right h,min_eq_right (pow_le_pow_left₀ hH h _)]
  rw [hmin,← Real.rpow_natCast,← Real.rpow_mul (le_min (norm_nonneg _) hH)]
  congr 1
  push_cast
  ring

theorem clippedSquarePower_bounds (p H x : ℝ) (hp : 0 ≤ p) (hH : 0 ≤ H) (hx : 0 ≤ x) :
    0 ≤ clippedSquarePower p H x ∧ clippedSquarePower p H x ≤ H^p := by
  unfold clippedSquarePower
  have h : (H^2)^(p/2) = H^p := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hH]
    congr 1
    push_cast
    ring
  exact ⟨Real.rpow_nonneg (le_min hx (sq_nonneg _)) _,(Real.rpow_le_rpow (le_min hx (sq_nonneg _))
    (min_le_right _ _) (by linarith)).trans_eq h⟩

theorem clippedSquarePower_lipschitz (p H x y : ℝ) (hp : 2 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |clippedSquarePower p H x-clippedSquarePower p H y| ≤ (p/2)*(H^2)^(p/2-1)*|x-y| := by
  unfold clippedSquarePower
  refine (rpow_abs_difference_bound (p/2) _ _ _ (by linarith)
     (le_min hx (sq_nonneg _)) (le_min hy (sq_nonneg _)) (min_le_right _ _) (min_le_right _ _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := abs_min_sub_min_le_max x (H^2) y (H^2)
  simpa using h

theorem small_osc_parameter (R C ε : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t*R ≤ 1 ∧ C*t^2 ≤ ε/2 := by
  let t := min (1/(R+1)) (Real.sqrt (ε/(2*(C+1))))
  have hden : 0 < 2*(C+1) := by linarith
  have hdiv : 0 < ε/(2*(C+1)) := div_pos hε hden
  have ht : 0 < t := lt_min (by positivity) (Real.sqrt_pos.2 hdiv)
  refine ⟨t,ht,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right (min_le_left (1/(R+1)) (Real.sqrt (ε/(2*(C+1))))) hR
    refine h.trans ?_
    rw [div_mul_eq_mul_div,one_mul,div_le_one (by positivity : 0 < R+1)]
    linarith
  · have hs := pow_le_pow_left₀ ht.le (min_le_right (1/(R+1)) (Real.sqrt (ε/(2*(C+1))))) 2
    rw [Real.sq_sqrt hdiv.le] at hs
    refine (mul_le_mul_of_nonneg_left hs hC).trans ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).2
    nlinarith

theorem radial_fourier_approx {J E F : Type} [Fintype J] [SeminormedAddCommGroup E] [AddCommGroup F]
    (L : F → E → ℝ) (h0 : ∀ z, L 0 z = 0)
    (ha : ∀ s t z, L (s+t) z = L s z + L t z)
    (d : J → E → ℝ) (hnorm : ∀ z, ‖z‖^2 = ∑ j, (d j z)^2)
    (hd : ∀ j z, |d j z| ≤ ‖z‖)
    (hq : ∀ t : ℝ, ∃ q : J → F, ∀ j z, L (q j) z = t*d j z)
    (p H R ε : ℝ) (hp : 2 ≤ p) (hH : 0 ≤ H) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ (S : Finset F) (b : F → ℂ),
      (∀ z, ‖∑ t ∈ S, b t * Complex.exp ((L t z:ℂ)*Complex.I)‖ ≤ H^p+ε) ∧
      (∀ z, ‖z‖ ≤ R →
        ‖(∑ t ∈ S, b t * Complex.exp ((L t z:ℂ)*Complex.I))-(truncatedNormPower p H z:ℂ)‖ ≤ ε) := by
  classical
  let C := (p/2)*(H^2)^(p/2-1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC' : 0 ≤ C*(Fintype.card J:ℝ)*R^4 := by positivity
  obtain ⟨t,ht,htR,htErr⟩ := small_osc_parameter R (C*(Fintype.card J:ℝ)*R^4) ε hR hC' hε
  obtain ⟨q,hq'⟩ := hq t
  let B := (Fintype.card J:ℝ)*(4/t^2)
  have hcont : Continuous (clippedSquarePower p H) := by
    unfold clippedSquarePower
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ p/2)).comp (continuous_id.min continuous_const)
  obtain ⟨a, hApprox⟩ := exists_polynomial_near_of_continuousOn 0 B (clippedSquarePower p H)
    hcont.continuousOn (ε/2) (by linarith)
  let g := oscRadial d t
  have hg := oscRadial_mem L h0 ha d t q hq'
  have hPoly := finiteFourier_polynomial_mem (finiteFourierHom L h0 ha).range g hg a
  obtain ⟨b,hb⟩ := hPoly
  have he (z : E) : ∑ u ∈ b.support, b u * Complex.exp ((L u z:ℂ)*Complex.I) = (a.eval (g z):ℝ) := by
    rw [← finiteFourierHom_apply L h0 ha b z]
    exact congrFun hb z
  have hPolyBound (z : E) : |a.eval (g z) - clippedSquarePower p H (g z)| ≤ ε/2 :=
    (hApprox _ ⟨oscRadial_nonneg d t z,oscRadial_le d t z⟩).le
  refine ⟨b.support,b,?_,?_⟩
  · intro z
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    obtain ⟨h₁,h₂⟩ := clippedSquarePower_bounds p H (g z) (by linarith) hH (oscRadial_nonneg d t z)
    have hh := hPolyBound z
    rw [abs_le] at hh ⊢
    constructor <;> linarith [Real.rpow_nonneg hH p]
  · intro z hz
    rw [he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hosc := oscRadial_error d t R ht hR htR z (fun j => (hd j z).trans hz)
    rw [← hnorm z] at hosc
    have hclip := clippedSquarePower_lipschitz p H (g z) (‖z‖^2) hp (oscRadial_nonneg d t z) (sq_nonneg _)
    rw [clippedSquarePower_norm p H hH z] at hclip
    have hh := hclip.trans (mul_le_mul_of_nonneg_left hosc hC)
    have hmul : C*((Fintype.card J:ℝ)*(t^2*R^4)) ≤ ε/2 := by
      convert htErr using 1 <;> ring
    have hDiff : |clippedSquarePower p H (g z)-truncatedNormPower p H z| ≤ ε/2 := hh.trans hmul
    exact (abs_sub_le _ (clippedSquarePower p H (g z)) _).trans (by linarith [hPolyBound z])

#print axioms radial_fourier_approx
end
end RosWeighted
