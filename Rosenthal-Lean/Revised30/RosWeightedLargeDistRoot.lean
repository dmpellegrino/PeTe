import RosWeightedLargeDistNumeric
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] {n N : ℕ}
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem large_dist_root (hp : 2 < p.toReal) (C t : ℝ) (hC : 0 ≤ C) (ht : 1 ≤ t)
    (w : Fin n → ℝ) (S : (Fin n → K) →ₗ[K] (Fin N → K))
    (hS : ∀ x, (X p w x)^p.toReal/((2:ℝ)^(p.toReal/2-1)*t^p.toReal) ≤ RosComplex.lp p (S x)^p.toReal ∧
      RosComplex.lp p (S x)^p.toReal ≤ ((2:ℝ)^p.toReal+C)*(X p w x)^p.toReal) :
    Fits p (K:=K) w (2*(((2:ℝ)^p.toReal+C)*(2:ℝ)^(p.toReal/2-1))^(1/p.toReal)*t) N ∧
    FitsY p (K:=K) w (2*(((2:ℝ)^p.toReal+C)*(2:ℝ)^(p.toReal/2-1))^(1/p.toReal)*t) N := by
  let r := p.toReal
  have hr : 0 < r := by dsimp [r]; linarith
  let B := (2:ℝ)^(r/2-1)
  let H := (2:ℝ)^r+C
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  have ht0 : 0 < t := by linarith
  have hH : 0 < H := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (by norm_num) _) hC
  let a := (B^(1/r)*t)⁻¹
  let D := (H*B)^(1/r)*t
  have ha : 0 < a := by dsimp [a]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hap : a^r=1/(B*t^r) := by
    unfold a
    rw [Real.inv_rpow (mul_nonneg (Real.rpow_nonneg hB.le _) ht0.le),Real.mul_rpow (Real.rpow_nonneg hB.le _) ht0.le,
      ← Real.rpow_mul hB.le,show 1/r*r=1 by field_simp,Real.rpow_one,one_div]
  have hDp : D^r=(H*B)*t^r := by
    unfold D
    rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hH.le hB.le) _) ht0.le,
      ← Real.rpow_mul (mul_nonneg hH.le hB.le),show 1/r*r=1 by field_simp,Real.rpow_one]
  have hbounds (x : Fin n → K) : a*X p w x ≤ RosComplex.lp p (S x) ∧
      RosComplex.lp p (S x) ≤ a*D*X p w x := by
    have hx := X_nonneg p w x
    constructor
    · apply (Real.rpow_le_rpow_iff (mul_nonneg ha.le hx) (norm_nonneg _) hr).1
      rw [Real.mul_rpow ha.le hx,hap,one_div,← div_eq_inv_mul]
      exact (hS x).1
    · apply (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg (mul_nonneg ha.le hD.le) hx) hr).1
      rw [Real.mul_rpow (mul_nonneg ha.le hD.le) hx,Real.mul_rpow ha.le hD.le,hap,hDp]
      have he : 1/(B*t^r)*(H*B*t^r)=H := by field_simp [hB.ne',(Real.rpow_pos_of_pos ht0 r).ne'] <;> ring
      rw [he]
      exact (hS x).2
  have hf : Fits p (K:=K) w D N := ⟨a,ha,S,hbounds⟩
  have hfy : FitsY p (K:=K) w (2*D) N := by
    refine ⟨a/2,by positivity,S,?_⟩
    intro x
    have hXY := compare_XY p hp w x
    constructor
    · exact (show a/2*Y p w x ≤ a*X p w x by nlinarith [mul_le_mul_of_nonneg_left hXY.2 ha.le]).trans (hbounds x).1
    · exact (hbounds x).2.trans (by nlinarith [mul_le_mul_of_nonneg_left hXY.1 (mul_nonneg ha.le hD.le)])
  have htEq : 2*(((2:ℝ)^p.toReal+C)*(2:ℝ)^(p.toReal/2-1))^(1/p.toReal)*t=2*D := by dsimp [D,H,B,r]; ring
  rw [htEq]
  exact ⟨fits_increase p w (by linarith) hf,hfy⟩

#print axioms large_dist_root
end
end RosWeighted
