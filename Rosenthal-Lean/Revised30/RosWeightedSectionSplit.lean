import RosWeightedSectionGaussianMean
import RosWeightedFrameSignMatrix
open Finset
namespace RosWeighted
noncomputable section

def sectionSplit {k : ℕ} (q : ℕ) (u : Fin k → ℝ) : Fin (k*q) → ℝ :=
  fun j => u (finProdFinEquiv.symm j).1 / Real.sqrt q

theorem sectionSplit_second {k q : ℕ} (hq : 0 < q) (u : Fin k → ℝ) :
    ∑ i, (sectionSplit q u i)^2 = ∑ i, u i^2 := by
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=k) (n:=q)) (fun i => (sectionSplit q u i)^2),
    Fintype.sum_prod_type]
  simp only [sectionSplit,Equiv.symm_apply_apply,div_pow,Real.sq_sqrt hqR.le,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin, mul_div_cancel_left₀ _ hqR.ne']
  apply sum_congr rfl
  intro i hi
  field_simp [hqR.ne']

theorem sectionSplit_p {k q : ℕ} (hq : 0 < q) (p : ℝ) (u : Fin k → ℝ) :
    ∑ i, |sectionSplit q u i|^p = (q:ℝ)^(1-p/2)*∑ i, |u i|^p := by
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hs : 0 < Real.sqrt (q:ℝ) := Real.sqrt_pos.2 hqR
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=k) (n:=q)) (fun i => |sectionSplit q u i|^p),
    Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [sectionSplit,Equiv.symm_apply_apply,abs_div,abs_of_pos hs,
    Real.div_rpow (abs_nonneg _) hs.le,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hqR.le,show (1/2:ℝ)*p=p/2 by ring,
    Real.rpow_sub hqR,Real.rpow_one]
  ring

theorem section_unit_p_sum {k : ℕ} (p : ℝ) (hp : 2 < p) (u : Fin k → ℝ)
    (hu : ∑ i, u i^2 = 1) :
    ∑ i, |u i|^p ≤ 1 := by
  rw [← hu]
  apply sum_le_sum
  intro i hi
  have h := single_le_sum (f:=fun j=>u j^2) (fun j (_:j ∈ univ) => sq_nonneg _) hi
  rw [hu] at h
  change u i^2 ≤ 1 at h
  have ha : |u i| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith)
  by_cases hz : u i = 0
  · simp [hz,Real.zero_rpow (by linarith : p ≠ 0)]
  have hh := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hz) ha hp.le
  rwa [Real.rpow_two,sq_abs] at hh

/-- Repeating each coefficient q times and dividing by sqrt q leaves the
variance unchanged and makes the p-Lindeberg quantity uniformly small. -/
theorem section_split_gaussian_mean (p δ : ℝ) (hp : 2 < p) (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ ∀ (k : ℕ) (u : Fin k → ℝ), ∑ i, u i^2 = 1 →
      (∑ i, (sectionSplit q u i)^2 = 1) ∧
      |sectionRowMean p (sectionSplit q u) - rosGaussianRealBeta p| ≤ δ := by
  obtain ⟨c,hc,hCLT⟩ := section_row_mean_gaussian p δ hp hδ
  let r := p/2-1
  have hr : 0 < r := by dsimp [r]; linarith
  let T := max 1 ((1/c)^(1/r))
  let q := ⌈T⌉₊
  have hT : 1 ≤ T := le_max_left _ _
  have hqR : T ≤ (q:ℝ) := Nat.le_ceil _
  have hq : 0 < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
  have hpow : (q:ℝ)^(1-p/2) ≤ c := by
    have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : 0 ≤ 1/c) _) ((le_max_right 1 ((1/c)^(1/r))).trans hqR) hr.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1/c),one_div_mul_cancel hr.ne',Real.rpow_one] at hh
    rw [show 1-p/2 = -r by dsimp [r]; ring,Real.rpow_neg hq'.le]
    rw [← one_div]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hq' _)).2
    have h := (div_le_iff₀ hc).1 hh
    nlinarith
  refine ⟨q,hq,?_⟩
  intro k u hu
  have h2 : ∑ i, (sectionSplit q u i)^2 = 1 := (sectionSplit_second hq u).trans hu
  refine ⟨h2,hCLT (k*q) (sectionSplit q u) h2 ?_⟩
  rw [sectionSplit_p hq]
  exact (mul_le_mul_of_nonneg_left (section_unit_p_sum p hp u hu) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (by simpa using hpow)

/-- The replication map in Euclidean coordinates. -/
def sectionSplitLinear (k q : ℕ) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k*q)) :=
  ((WithLp.linearEquiv 2 ℝ (Fin (k*q) → ℝ)).symm.toLinearMap).comp
    ({ toFun := fun u => sectionSplit q (fun i => u i)
       map_add' := by intro u v; ext j; simp [sectionSplit,add_div]
       map_smul' := by intro a u; ext j; simp [sectionSplit,PiLp.smul_apply,Pi.smul_apply,smul_eq_mul,mul_div_assoc]
     } : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin (k*q) → ℝ))

theorem sectionSplitLinear_apply {k q : ℕ} (u : EuclideanSpace ℝ (Fin k)) (j : Fin (k*q)) :
    sectionSplitLinear k q u j = sectionSplit q (fun i => u i) j := rfl

#print axioms section_split_gaussian_mean
end
end RosWeighted
