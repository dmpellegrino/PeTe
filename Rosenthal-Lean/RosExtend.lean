import RosEuclid
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped ENNReal
open RosEuclid Finset
namespace RosExtend
noncomputable section
variable {p K a H : ℝ} {b N : ℕ}


/-- Net argument in real normed spaces. Only the norm estimates are needed
for the test points; these points need not themselves have norm one. -/
theorem net_extension {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (T : E →L[ℝ] F) (hK : 1 ≤ K)
    (test : ∀ x : E, ‖x‖ = 1 → ∃ y : E, ‖x-y‖ ≤ 1/(8*K) ∧ 1 ≤ ‖T y‖ ∧ ‖T y‖ ≤ K) :
    ∀ x, ‖x‖ ≤ 2 * ‖T x‖ ∧ 2 * ‖T x‖ ≤ 4*K * ‖x‖ := by
  have hk : 0 < K := by linarith
  have close (x y : E) (hd : ‖x-y‖ ≤ 1/(8*K)) :
      |‖T x‖ - ‖T y‖| ≤ ‖T‖ * (1/(8*K)) := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  have op : ‖T‖ ≤ K + ‖T‖ * (1/(8*K)) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    obtain ⟨y,hy,_,hu⟩ := test x hx
    linarith [(abs_le.mp (close x y hy)).2]
  have op' : ‖T‖ ≤ 2*K := by
    have h : 1/(8*K) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [mul_le_mul_of_nonneg_left h (norm_nonneg T)]
  have lo (x : E) (hx : ‖x‖ = 1) : 1 ≤ 2 * ‖T x‖ := by
    obtain ⟨y,hy,hl,_⟩ := test x hx
    have h := mul_le_mul_of_nonneg_right op' (by positivity : 0 ≤ 1/(8*K))
    rw [show 2*K * (1/(8*K)) = 1/4 by field_simp; ring] at h
    linarith [(abs_le.mp (close x y hy)).1]
  intro x
  constructor
  · by_cases hx : x = 0
    · simp [hx]
    have hpos := norm_pos_iff.mpr hx
    have hs : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have h := lo _ hs
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      mul_left_comm, le_inv_mul_iff₀ hpos, mul_one] at h
    exact h
  · linarith [(T.le_opNorm x).trans (mul_le_mul_of_nonneg_right op' (norm_nonneg x))]

lemma norm_eucl (x : EuclideanSpace ℝ (Fin b)) :
    ‖x‖ = eucl ((WithLp.linearEquiv 2 ℝ (Fin b → ℝ)) x) := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
  simp only [eucl, Real.norm_eq_abs, sq_abs]
  rfl

lemma norm_lp (hp : 2 < p) (x : Fin N → ℝ) :
    ‖(WithLp.linearEquiv (ENNReal.ofReal p) ℝ (Fin N → ℝ)).symm x‖ = lp p x := by
  have hp' : 0 < p := by linarith
  rw [PiLp.norm_eq_sum (by rw [ENNReal.toReal_ofReal hp'.le]; exact hp' :
    0 < (ENNReal.ofReal p).toReal)]
  simp only [lp, ENNReal.toReal_ofReal hp'.le, Real.norm_eq_abs]
  rfl

lemma linear_extension (hp : 2 < p) (hK : 1 ≤ K)
    (s : Finset (Fin b → ℝ))
    (cover : ∀ x, eucl x = 1 → ∃ y ∈ s, eucl (x-y) ≤ 1/(8*K))
    (T : (Fin b → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (bound : ∀ y ∈ s, 1 ≤ lp p (T y) ∧ lp p (T y) ≤ K) :
    ∀ x, eucl x ≤ 2 * lp p (T x) ∧ 2 * lp p (T x) ≤ 4*K * eucl x := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let u := WithLp.linearEquiv 2 ℝ (Fin b → ℝ)
  let v := WithLp.linearEquiv (ENNReal.ofReal p) ℝ (Fin N → ℝ)
  let A : EuclideanSpace ℝ (Fin b) →L[ℝ] PiLp (ENNReal.ofReal p) (fun _ : Fin N => ℝ) :=
    LinearMap.toContinuousLinearMap (v.symm.toLinearMap.comp (T.comp u.toLinearMap))
  have normA (x : EuclideanSpace ℝ (Fin b)) : ‖A x‖ = lp p (T (u x)) :=
    norm_lp hp _
  have test (x : EuclideanSpace ℝ (Fin b)) (hx : ‖x‖ = 1) :
      ∃ y, ‖x-y‖ ≤ 1/(8*K) ∧ 1 ≤ ‖A y‖ ∧ ‖A y‖ ≤ K := by
    obtain ⟨y,hy,hd⟩ := cover (u x) ((norm_eucl x).symm.trans hx)
    refine ⟨u.symm y, ?_, ?_⟩
    · rw [norm_eucl]
      change eucl (u (x - u.symm y)) ≤ _
      rw [map_sub, u.apply_symm_apply]
      exact hd
    · rw [normA, u.apply_symm_apply]
      exact bound y hy
  intro x
  have h := net_extension A hK test (u.symm x)
  rw [normA, u.apply_symm_apply] at h
  have he : ‖u.symm x‖ = eucl x := (norm_eucl _).trans (congrArg eucl (u.apply_symm_apply x))
  rwa [he] at h

lemma lp_nonneg (p : ℝ) (x : Fin N → ℝ) : 0 ≤ lp p x :=
  Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

lemma lp_smul (hp : 2 < p) (ha : 0 ≤ a) (x : Fin N → ℝ) :
    lp p (a • x) = a * lp p x := by
  have hp' : 0 < p := by linarith
  have h : 0 ≤ ∑ i, |x i|^p := sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  unfold lp
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha, Real.mul_rpow ha
    (abs_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg ha p) h, one_div, Real.rpow_rpow_inv ha hp'.ne']

theorem extend (hp : 2 < p) (hK : 1 ≤ K)
    (s : Finset (Fin b → ℝ))
    (cover : ∀ x, eucl x = 1 → ∃ y ∈ s, eucl (x-y) ≤ 1/(8*K))
    (T : (Fin b → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (bound : ∀ y ∈ s, 1 ≤ lp p (T y) ∧ lp p (T y) ≤ K) :
    ∃ S : (Fin b → ℝ) →ₗ[ℝ] (Fin N → ℝ), ∀ x,
      (∑ i, x i ^ 2)^(p/2) ≤ ∑ j, |S x j|^p ∧
      (∑ j, |S x j|^p) ≤ (4*K)^p * (∑ i, x i ^ 2)^(p/2) := by
  have hp' : 0 < p := by linarith
  have hk : 0 < K := by linarith
  refine ⟨(2:ℝ) • T, ?_⟩
  intro x
  have hn : 0 ≤ eucl x := Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _
  obtain ⟨hl,hu⟩ := linear_extension hp hK s cover T bound x
  rw [LinearMap.smul_apply, ← lp_pow hp', ← eucl_pow, lp_smul hp (by norm_num),
    ← Real.mul_rpow (by positivity) hn]
  exact ⟨Real.rpow_le_rpow hn hl hp'.le, Real.rpow_le_rpow (hn.trans hl) hu hp'.le⟩

theorem normalise (hp : 2 < p) (ha : 0 < a) (hH : 1 ≤ H)
    (s : Finset (Fin b → ℝ)) (T : (Fin b → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (bound : ∀ y ∈ s, 1 ≤ a * (∑ j, |T y j| ^ p) ∧ a * (∑ j, |T y j| ^ p) ≤ H) :
    ∃ S : (Fin b → ℝ) →ₗ[ℝ] (Fin N → ℝ), ∀ y ∈ s,
      1 ≤ lp p (S y) ∧ lp p (S y) ≤ H^(1/p) := by
  have hp' : 0 < p := by linarith
  have hH' : 0 < H := by linarith
  refine ⟨a^(1/p) • T, ?_⟩
  intro y hy
  obtain ⟨hl,hu⟩ := bound y hy
  rw [LinearMap.smul_apply, lp_smul hp (by positivity)]
  have he : a^(1/p) * lp p (T y) = (a * (∑ j, |T y j| ^ p))^(1/p) :=
    (Real.mul_rpow ha.le (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)).symm
  rw [he]
  exact ⟨Real.one_le_rpow hl (by positivity), Real.rpow_le_rpow (zero_le_one.trans hl) hu
    (by positivity)⟩

theorem extend_powered (hp : 2 < p) (ha : 0 < a) (hH : 1 ≤ H)
    (s : Finset (Fin b → ℝ))
    (cover : ∀ x, eucl x = 1 → ∃ y ∈ s, eucl (x-y) ≤ 1/(8*H^(1/p)))
    (T : (Fin b → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (bound : ∀ y ∈ s, 1 ≤ a * (∑ j, |T y j| ^ p) ∧ a * (∑ j, |T y j| ^ p) ≤ H) :
    ∃ S : (Fin b → ℝ) →ₗ[ℝ] (Fin N → ℝ), ∀ x,
      (∑ i, x i ^ 2)^(p/2) ≤ ∑ j, |S x j|^p ∧
      (∑ j, |S x j|^p) ≤ (4 * H^(1/p))^p * (∑ i, x i ^ 2)^(p/2) := by
  obtain ⟨S,hS⟩ := normalise hp ha hH s T bound
  have hp' : 0 < p := by linarith
  exact extend hp (Real.one_le_rpow hH (by positivity)) s cover S hS

#print axioms extend
#print axioms normalise
#print axioms extend_powered
end
end RosExtend
