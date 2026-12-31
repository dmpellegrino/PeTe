import RosWeightedCriticalUpperSampling
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] {n : ℕ}
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem critical_weighted_power_bound (hp : 2 < p.toReal) (w : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (x : Fin n → K) :
    (∑ i, (w i*‖x i‖)^2)^(p.toReal/2) ≤ (n:ℝ)^(p.toReal/2)*RosComplex.lp p x^p.toReal := by
  have hsum : (∑ i, (w i*‖x i‖)^2) ≤ (n:ℝ)*(RosComplex.lp p x)^2 := by
    calc
      _ ≤ ∑ i : Fin n, (RosComplex.lp p x)^2 := by
        apply sum_le_sum
        intro j hj
        have hcoord : ‖x j‖ ≤ RosComplex.lp p x := by
          exact PiLp.norm_apply_le ((WithLp.equiv p (Fin n → K)).symm x) j
        have hmul : w j*‖x j‖ ≤ RosComplex.lp p x :=
          (mul_le_of_le_one_left (norm_nonneg _) (hw1 j)).trans hcoord
        exact pow_le_pow_left₀ (mul_nonneg (hw j) (norm_nonneg _)) hmul 2
      _ = _ := by simp [sum_const,nsmul_eq_mul]
  have hh := Real.rpow_le_rpow (sum_nonneg fun i _ => sq_nonneg (w i*‖x i‖)) hsum
    (show 0 ≤ p.toReal/2 by linarith)
  have hn : 0 ≤ RosComplex.lp p x := norm_nonneg _
  rw [Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg _),← Real.rpow_two,
    ← Real.rpow_mul hn, show (2:ℝ)*(p.toReal/2)=p.toReal by ring] at hh
  exact hh

theorem critical_generic_X_power (hp : 2 < p.toReal) (w : Fin n → ℝ) (x : Fin n → K) :
    (X p w x)^p.toReal =
      max ((RosComplex.lp p x)^p.toReal) ((∑ i, (w i*‖x i‖)^2)^(p.toReal/2)) := by
  let A := RosComplex.lp p x
  let B := Real.sqrt (∑ i, (w i*‖x i‖)^2)
  have hB : B^p.toReal = (∑ i, (w i*‖x i‖)^2)^(p.toReal/2) := by
    unfold B
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (sum_nonneg fun i _ => sq_nonneg (w i*‖x i‖)),
      show (1/2:ℝ)*p.toReal=p.toReal/2 by ring]
  change (max A B)^p.toReal = _
  rw [← hB]
  change (max A B)^p.toReal = max (A^p.toReal) (B^p.toReal)
  have hA : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  rcases le_total A B with h|h
  · rw [max_eq_right h,max_eq_right (Real.rpow_le_rpow hA h (by linarith : 0 ≤ p.toReal))]
  · rw [max_eq_left h,max_eq_left (Real.rpow_le_rpow hB0 h (by linarith : 0 ≤ p.toReal))]

theorem critical_sampling_to_fits (hp : 2 < p.toReal) (w : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (beta : ℝ) (hbeta : 0 < beta)
    (phaseOK : K → Prop) (hsampling : SamplingApproximation p.toReal beta phaseOK) :
    ∃ N : ℕ, Fits p (K:=K) w ((2:ℝ)^(1/p.toReal)) N := by
  let b := 1+(n:ℝ)^(p.toReal/2)
  have hb : 1 ≤ b := by dsimp [b]; linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (p.toReal/2)]
  have hb0 : 0 < b := by linarith
  let r := 1/(2*b)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1/2 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity : 0 < 2*b)).2
    calc
      1 ≤ b := hb
      _ = _ := by ring
  let t := 1-r
  have ht : 0 < t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hpow : 0 < p.toReal := by linarith
  obtain ⟨M,hM,S,hS⟩ := critical_sampling_approx p hp w hw beta hbeta phaseOK hsampling r hr
  let T := ((t^(1/p.toReal):ℝ):K) • S
  have hT (x : Fin n → K) : RosComplex.lp p (T x)^p.toReal = t*RosComplex.lp p (S x)^p.toReal := by
    simp only [T,lp_pow_general p hpow,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _),← mul_sum,RCLike.norm_ofReal,
      abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    simp_rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (norm_nonneg _)]
    rw [← mul_sum]
    rw [← Real.rpow_mul ht.le, show (1/p.toReal)*p.toReal=1 by field_simp, Real.rpow_one]
  refine ⟨n+M,1,by norm_num,appendMap T,?_⟩
  intro x
  let A := RosComplex.lp p x^p.toReal
  let B := (∑ i, (w i*‖x i‖)^2)^(p.toReal/2)
  let Q := (X p w x)^p.toReal
  let U := RosComplex.lp p (S x)^p.toReal
  let V := RosComplex.lp p (appendMap T x)^p.toReal
  have hA : 0 ≤ A := Real.rpow_nonneg (norm_nonneg _) _
  have hB : 0 ≤ B := Real.rpow_nonneg (sum_nonneg fun i _ => sq_nonneg (w i*‖x i‖)) _
  have hU : 0 ≤ U := Real.rpow_nonneg (norm_nonneg _) _
  have hQ : Q = max A B := critical_generic_X_power p hp w x
  have hAQ : A ≤ Q := hQ ▸ le_max_left _ _
  have hBQ : B ≤ Q := hQ ▸ le_max_right _ _
  have hQ0 : 0 ≤ Q := hA.trans hAQ
  have hV : V = A+t*U := by dsimp [V,A,U]; rw [lp_append_pow p hpow,hT]
  have hBA : B ≤ b*A := (critical_weighted_power_bound p hp w hw hw1 x).trans (by dsimp [b,A]; nlinarith)
  have hrb : 2*r*b=1 := by dsimp [r]; field_simp
  have hrBA : 2*r*B ≤ A := by
    have hh := mul_le_mul_of_nonneg_left hBA (show 0 ≤ 2*r by positivity)
    rw [← mul_assoc,hrb,one_mul] at hh
    exact hh
  have hE : |U-B| ≤ r*Q := hS x
  obtain ⟨hEl,hEu⟩ := abs_le.mp hE
  have hl : Q ≤ V := by
    rw [hV,hQ]
    apply max_le
    · exact le_add_of_nonneg_right (mul_nonneg ht.le hU)
    · by_cases h : B ≤ A
      · exact h.trans (le_add_of_nonneg_right (mul_nonneg ht.le hU))
      · have h' : A ≤ B := le_of_not_ge h
        have hq : Q=B := hQ.trans (max_eq_right h')
        rw [hq] at hEl
        have hh := mul_le_mul_of_nonneg_left (show B-r*B ≤ U by linarith) ht.le
        have hrr : 0 ≤ r*r*B := by positivity
        dsimp [t] at hh ⊢
        nlinarith
  have hu : V ≤ 2*Q := by
    have hh := mul_le_mul_of_nonneg_left (show U ≤ Q+r*Q by linarith) ht.le
    rw [hV]
    dsimp [t] at hh ⊢
    nlinarith [mul_nonneg (mul_nonneg hr.le hr.le) hQ0]
  have hX : 0 ≤ X p w x := X_nonneg p w x
  have hLp : 0 ≤ RosComplex.lp p (appendMap T x) := norm_nonneg _
  have hD : 0 ≤ (2:ℝ)^(1/p.toReal) := Real.rpow_nonneg (by norm_num) _
  have hDpow : ((2:ℝ)^(1/p.toReal))^p.toReal = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),show (1/p.toReal)*p.toReal=1 by field_simp,Real.rpow_one]
  simp only [one_mul]
  constructor
  · exact (Real.rpow_le_rpow_iff hX hLp hpow).mp hl
  · apply (Real.rpow_le_rpow_iff hLp (mul_nonneg hD hX) hpow).mp
    rw [Real.mul_rpow hD hX,hDpow]
    exact hu

#print axioms critical_sampling_to_fits
end
end RosWeighted
