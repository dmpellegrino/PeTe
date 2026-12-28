import FarmerJohnson.ZZZZK33TrianglesExact
import FarmerJohnson.ZZZZK33UniformGap
import FarmerJohnson.ZZZK33OrdinarySup

/-! The Hilbert-valued counterexample: its ordinary Lipschitz 2-summing
constant is exactly sqrt(9/8), and all eligible precompositions through
a uniformly convex space have a common strictly smaller constant. -/

open scoped BigOperators
namespace FarmerJohnson.K33
open K33Lift

noncomputable section

private theorem explicit_rpow_two (x : ℝ) : Real.rpow x 2 = x^2 := Real.rpow_two x
private theorem explicit_rpow_half (x : ℝ) : Real.rpow x (1/2) = Real.sqrt x :=
  (Real.sqrt_eq_rpow x).symm

def TriangleOrdinaryAdmissible (C : ℝ) : Prop :=
  ∀ w : Fin 6 → Fin 6 → ℝ, (∀ i j, 0 ≤ w i j) →
    Real.sqrt (triangleNumerator w) ≤ C * ordinaryScalarDenominator w 2

theorem triangleOrdinary_isLeast :
    IsLeast {C : ℝ | TriangleOrdinaryAdmissible C} (Real.sqrt (9/8)) := by
  constructor
  · intro w hw
    have h := Real.sqrt_le_sqrt (triangleNumerator_upper w hw)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 9/8)] at h
    rw [ordinaryScalarDenominator_eq w hw 2 (by norm_num), explicit_rpow_half]
    exact h
  · intro C hC
    have h := hC sideWeights sideWeights_nonneg
    rw [triangleNumerator_side, ordinaryScalarDenominator_eq sideWeights sideWeights_nonneg 2
      (by norm_num), triangleDenominator_side, explicit_rpow_half] at h
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 9) 8]
    exact (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).2 h

def triangleOrdinaryConstant : ℝ := sInf {C : ℝ | TriangleOrdinaryAdmissible C}

theorem triangleOrdinaryConstant_eq :
    triangleOrdinaryConstant = Real.sqrt (9/8) := triangleOrdinary_isLeast.csInf_eq

theorem triangleOrdinaryConstant_manuscript :
    triangleOrdinaryConstant = 3/(2*Real.sqrt 2) := by
  rw [triangleOrdinaryConstant_eq]
  have hr : 0 ≤ 3/(2*Real.sqrt 2) := by positivity
  have hsq : (3/(2*Real.sqrt 2))^2 = (9/8 : ℝ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg hr]

def triangleListNumerator {ι : Type*} [Fintype ι] (u v : ι → Fin 6)
    (weights : ι → ℝ) : ℝ :=
  ∑ l, weights l * dist (triangleMap (u l)) (triangleMap (v l))^2

def TriangleListOrdinaryAdmissible (C : ℝ) : Prop :=
  ∀ (k : ℕ) (u v : Fin k → Fin 6) (weights : Fin k → ℝ), (∀ l, 0 ≤ weights l) →
    Real.sqrt (triangleListNumerator u v weights) ≤ C * listOrdinaryDenominator u v weights 2

theorem triangleListNumerator_eq {ι : Type*} [Fintype ι] (u v : ι → Fin 6)
    (weights : ι → ℝ) :
    triangleNumerator (matrixWeights u v weights) = triangleListNumerator u v weights :=
  matrixWeights_sum_eq u v weights (fun i j => dist (triangleMap i) (triangleMap j)^2)

theorem triangleOrdinaryAdmissible_iff (C : ℝ) :
    TriangleOrdinaryAdmissible C ↔ TriangleListOrdinaryAdmissible C := by
  constructor
  · intro h k u v weights hw
    have h' := h (matrixWeights u v weights) (matrixWeights_nonneg u v weights hw)
    rw [triangleListNumerator_eq, ordinaryScalarDenominator_eq _ (matrixWeights_nonneg u v weights hw) 2 (by norm_num),
      matrixWeights_denominator, ← listOrdinaryDenominator_eq u v weights hw 2 (by norm_num)] at h'
    exact h'
  · intro h w hw
    obtain ⟨k,u,v,weights,hweights,hmat⟩ := exists_list_matrix w hw
    have h' := h k u v weights hweights
    rw [← triangleListNumerator_eq, listOrdinaryDenominator_eq u v weights hweights 2
      (by norm_num), ← matrixWeights_denominator, hmat,
      ← ordinaryScalarDenominator_eq w hw 2 (by norm_num)] at h'
    exact h'

theorem triangleListOrdinary_isLeast :
    IsLeast {C : ℝ | TriangleListOrdinaryAdmissible C} (Real.sqrt (9/8)) := by
  refine ⟨(triangleOrdinaryAdmissible_iff _).1 triangleOrdinary_isLeast.1, ?_⟩
  intro C hC
  exact triangleOrdinary_isLeast.2 ((triangleOrdinaryAdmissible_iff _).2 hC)

/-- The two distinct per-pair gains for the Hilbert image. -/
def triangleGapConstant (ε : ℝ) : ℝ :=
  min (8/9+ε^2/36) ((1-ε)^2)

theorem triangleGapConstant_gt (ε : ℝ) (hε : 0 < ε)
    (hc : (8/9 : ℝ) < (1-ε)^2) : (8/9 : ℝ) < triangleGapConstant ε := by
  exact lt_min (by nlinarith [sq_pos_of_pos hε]) hc

theorem triangleGapConstant_inverse (ε : ℝ) (hε : 0 < ε)
    (hc : (8/9 : ℝ) < (1-ε)^2) :
    (triangleGapConstant ε)⁻¹ =
      max ((3/2 : ℝ)/(4/3+ε^2/24)) (1/(1-ε)^2) := by
  let a : ℝ := 8/9+ε^2/36
  let b : ℝ := (1-ε)^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; linarith
  have hr : a⁻¹ = (3/2 : ℝ)/(4/3+ε^2/24) := by
    dsimp [a]
    have hd : (4/3+ε^2/24 : ℝ) ≠ 0 := by positivity
    have hd' : (8/9+ε^2/36 : ℝ) ≠ 0 := by positivity
    field_simp [hd,hd']
    ring
  rw [← hr, one_div]
  change (min a b)⁻¹ = max a⁻¹ b⁻¹
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_left (inv_anti₀ ha hab)]
  · rw [min_eq_right hba, max_eq_right (inv_anti₀ hb hba)]

theorem small_epsilon_cross (ε : ℝ) (hε : ε < 1/100) :
    (8/9 : ℝ) < (1-ε)^2 := by
  nlinarith [sq_nonneg ε]

/-- The stronger same-side constant is inherited from the exact lifted
family, whereas cross-side pairs use their larger pointwise bound. -/
theorem triangle_lifted_pointwise {α : Type*} [PseudoMetricSpace α]
    (S : α → Fin 6) (hS : Separated S)
    (ε : ℝ) (hε : 0 < ε) (hεmax : ε < 1/100) (hpack : NoThreeNear (α := α) ε)
    (x y : α) :
    triangleGapConstant ε * Real.rpow (dist (triangleMap (S x)) (triangleMap (S y))) 2 ≤
      (Fintype.card FamilyIndex : ℝ)⁻¹ * ∑ ω : FamilyIndex,
        Real.rpow |liftedTest S ε ω.1 ω.2 x-liftedTest S ε ω.1 ω.2 y| 2 := by
  have hε1 : ε < 1 := by linarith
  have hcross := small_epsilon_cross ε hεmax
  have hεsq : ε^2 ≤ ε := by
    nlinarith [mul_nonneg hε.le (show 0 ≤ 1-ε by linarith)]
  have hgap : gapConstant 2 ε = 1/3+ε^2/96 := by
    unfold gapConstant
    simp only [explicit_rpow_two]
    norm_num
    linarith
  by_cases he : S x = S y
  · simp only [he, dist_self, explicit_rpow_two, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]
    exact mul_nonneg (by positivity : 0 ≤ (Fintype.card FamilyIndex : ℝ)⁻¹)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · by_cases hs : side (S x) = side (S y)
    · have h := lifted_family_pointwise S hS 2 ε (by norm_num) hε hε1 hpack x y
      rw [graphDist_same hs he, Nat.cast_ofNat, hgap, explicit_rpow_two] at h
      calc
        _ ≤ (8/9+ε^2/36) * Real.rpow (dist (triangleMap (S x)) (triangleMap (S y))) 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg dist_nonneg _)
        _ = (1/3+ε^2/96) * (2:ℝ)^2 := by
          rw [explicit_rpow_two, triangleMap_same_dist_sq he hs]
          ring
        _ ≤ _ := h
    · rw [triangleMap_cross_dist hs, explicit_rpow_two, one_pow, mul_one]
      have hcrossAll : ∀ ω : FamilyIndex, (1-ε)^2 ≤
          Real.rpow |liftedTest S ε ω.1 ω.2 x-liftedTest S ε ω.1 ω.2 y| 2 := by
        intro ω
        rw [explicit_rpow_two]
        exact (sq_le_sq₀ (by linarith) (abs_nonneg _)).2
          (lifted_cross_all S ε hε.le hε1.le ω.1 ω.2 x y hs)
      exact (min_le_right _ _).trans (family_average_ge_of_pointwise _ _ hcrossAll)

theorem triangle_precomposition_powered_bound {α : Type*} [PseudoMetricSpace α] [Fintype α]
    (S : α → Fin 6) (hS : Separated S) (w : α → α → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (ε : ℝ) (hε : 0 < ε) (hεmax : ε < 1/100) (hpack : NoThreeNear (α := α) ε) :
    finiteNumerator (fun x y => dist (triangleMap (S x)) (triangleMap (S y))) w 2 ≤
      (max ((3/2 : ℝ)/(4/3+ε^2/24)) (1/(1-ε)^2)) * finiteDenominator dist w 2 := by
  have hε1 : ε < 1 := by linarith
  have hc := triangleGapConstant_gt ε hε (small_epsilon_cross ε hεmax)
  have h := finite_family_powered_bound dist (fun x y => dist (triangleMap (S x))
    (triangleMap (S y))) w hw 2 (by norm_num) (triangleGapConstant ε)
    (by linarith) (fun ω : FamilyIndex => liftedTest S ε ω.1 ω.2)
    (fun ω x y => liftedTest_contraction S hS ε hε.le hε1.le ω.1 ω.2 x y)
    (triangle_lifted_pointwise S hS ε hε hεmax hpack)
  rwa [triangleGapConstant_inverse ε hε (small_epsilon_cross ε hεmax)] at h

theorem triangle_precomposition_constant_lt (ε : ℝ) (hε : 0 < ε)
    (hεmax : ε < 1/100) :
    max ((3/2 : ℝ)/(4/3+ε^2/24)) (1/(1-ε)^2) < (9/8 : ℝ) := by
  have hc := small_epsilon_cross ε hεmax
  have hg := triangleGapConstant_gt ε hε hc
  rw [← triangleGapConstant_inverse ε hε hc, ← one_div]
  exact (div_lt_iff₀ (by linarith : 0 < triangleGapConstant ε)).2 (by linarith)

/-- The exact strict uniform bound appearing in the manuscript, for every
finite domain isometrically embedded in a real uniformly convex space. -/
theorem triangle_uniform_powered_gap (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [UniformConvexSpace V] :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/100 ∧
      max ((3/2 : ℝ)/(4/3+ε^2/24)) (1/(1-ε)^2) < (9/8 : ℝ) ∧
      ∀ (α : Type*) [PseudoMetricSpace α] [Fintype α] (ι : α → V), Isometry ι →
      ∀ (S : α → Fin 6), Separated S → ∀ (w : α → α → ℝ), (∀ x y, 0 ≤ w x y) →
        finiteNumerator (fun x y => dist (triangleMap (S x)) (triangleMap (S y))) w 2 ≤
          (max ((3/2 : ℝ)/(4/3+ε^2/24)) (1/(1-ε)^2)) * finiteDenominator dist w 2 := by
  obtain ⟨ε,hε,_,hεmax,hpack⟩ :=
    K33Packing.exists_closedBall_packing_gap_lt (V := V) (1/100 : ℝ) (by norm_num)
  refine ⟨ε,hε,hεmax,triangle_precomposition_constant_lt ε hε hεmax,?_⟩
  intro α _ _ ι hι S hS w hw
  exact triangle_precomposition_powered_bound S hS w hw ε hε hεmax
    (noThreeNear_of_isometry ι hι ε hpack)

end
end FarmerJohnson.K33

#print axioms FarmerJohnson.K33.triangleOrdinary_isLeast
#print axioms FarmerJohnson.K33.triangleOrdinaryConstant_eq
#print axioms FarmerJohnson.K33.triangleOrdinaryConstant_manuscript
#print axioms FarmerJohnson.K33.triangleListNumerator_eq
#print axioms FarmerJohnson.K33.triangleOrdinaryAdmissible_iff
#print axioms FarmerJohnson.K33.triangleListOrdinary_isLeast
#print axioms FarmerJohnson.K33.triangleGapConstant_gt
#print axioms FarmerJohnson.K33.triangleGapConstant_inverse
#print axioms FarmerJohnson.K33.small_epsilon_cross
#print axioms FarmerJohnson.K33.triangle_lifted_pointwise
#print axioms FarmerJohnson.K33.triangle_precomposition_powered_bound
#print axioms FarmerJohnson.K33.triangle_precomposition_constant_lt
#print axioms FarmerJohnson.K33.triangle_uniform_powered_gap
