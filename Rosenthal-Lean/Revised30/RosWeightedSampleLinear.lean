import RosWeightedFiniteFourierComplex
import RosWeightedSamplingSpec
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] {J M n : ℕ} {l : Fin J → ℕ}

def sampleLinear (A : SamplingArray (M:=M) l K) : ((j : Fin J) → Fin (l j) → K) →ₗ[K] (Fin M → K) where
  toFun g := sampleValue A g
  map_add' x y := by
    funext s
    simp [sampleValue,mul_add,sum_add_distrib]
  map_smul' c x := by
    funext s
    simp only [sampleValue,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl
    intro j hj
    ring

theorem listMoment_smul (r : ℝ) (c : K) (g : (j : Fin J) → Fin (l j) → K) :
    listMoment r (c • g) = ‖c‖^r*listMoment r g := by
  simp only [listMoment,Pi.smul_apply,smul_eq_mul,norm_mul,
    Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
  simp_rw [← mul_sum,mul_div_assoc]
  rw [← mul_sum]

theorem sampleMoment_smul (r : ℝ) (A : SamplingArray (M:=M) l K) (c : K)
    (g : (j : Fin J) → Fin (l j) → K) :
    sampleMoment r A (c • g) = ‖c‖^r*sampleMoment r A g := by
  have he : sampleValue A (c • g) = c • sampleValue A g := (sampleLinear A).map_smul c g
  simp only [sampleMoment,he,Pi.smul_apply,smul_eq_mul,norm_mul,
    Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
  rw [← mul_sum,mul_div_assoc]

theorem listMoment_zero (r : ℝ) (hr : r ≠ 0) :
    listMoment r (0 : (j : Fin J) → Fin (l j) → K) = 0 := by
  simp [listMoment,Real.zero_rpow hr]

theorem sampleMoment_zero (r : ℝ) (hr : r ≠ 0) (A : SamplingArray (M:=M) l K) :
    sampleMoment r A 0 = 0 := by simp [sampleMoment,sampleValue,Real.zero_rpow hr]

theorem sample_listMoment_nonneg (r : ℝ) (g : (j : Fin J) → Fin (l j) → K) :
    0 ≤ listMoment r g := by
  unfold listMoment
  exact sum_nonneg fun j _ => div_nonneg (sum_nonneg fun a _ => Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)

theorem X_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : Fin n → ℝ) (x : Fin n → K) :
    0 ≤ X p w x := (norm_nonneg _).trans (le_max_left _ _)

theorem X_eq_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : Fin n → ℝ) (x : Fin n → K)
    (h : X p w x = 0) : x = 0 := by
  have hn : RosComplex.lp p x = 0 := le_antisymm (by rw [← h]; exact le_max_left _ _) (norm_nonneg _)
  unfold RosComplex.lp at hn
  apply (WithLp.equiv p (Fin n → K)).symm.injective
  exact norm_eq_zero.mp hn

theorem X_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : Fin n → ℝ) (c : K) (x : Fin n → K) :
    X p w (c • x) = ‖c‖*X p w x := by
  unfold X RosComplex.lp
  rw [show ((WithLp.equiv p (Fin n → K)).symm (c • x)) = c • (WithLp.equiv p (Fin n → K)).symm x by rfl,norm_smul]
  have he : (∑ i, (w i*‖(c • x) i‖)^2) = ‖c‖^2*(∑ i, (w i*‖x i‖)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    simp [Pi.smul_apply,smul_eq_mul,norm_mul]
    ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),mul_max_of_nonneg _ _ (norm_nonneg _)]

#print axioms sampleLinear
#print axioms listMoment_smul
#print axioms sampleMoment_smul
#print axioms X_smul
end
end RosWeighted
