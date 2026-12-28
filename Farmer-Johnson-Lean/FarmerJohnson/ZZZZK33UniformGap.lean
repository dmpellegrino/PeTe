import FarmerJohnson.K33Lift
import FarmerJohnson.K33Packing
import FarmerJohnson.K33GoodSingleton
import FarmerJohnson.K33FamilyCounting
import FarmerJohnson.K33GapReduction

/-! The lifted family of scalar contractions and the uniform gap
for finite subsets of a uniformly convex normed space. -/

noncomputable section
open scoped BigOperators

namespace FarmerJohnson.K33
open K33Lift

variable {α : Type*} [PseudoMetricSpace α]

/-- Isometric pullback of the packing condition. -/
theorem noThreeNear_of_isometry {V : Type*} [PseudoMetricSpace V]
    (ι : α → V) (hι : Isometry ι) (ε : ℝ)
    (hpack : NoThreeNear (α := V) ε) : NoThreeNear (α := α) ε := by
  intro c x y z hx hy hz hxy hxz hyz
  apply hpack (ι c) (ι x) (ι y) (ι z)
  · simpa only [Metric.mem_closedBall, hι.dist_eq] using hx
  · simpa only [Metric.mem_closedBall, hι.dist_eq] using hy
  · simpa only [Metric.mem_closedBall, hι.dist_eq] using hz
  · simpa only [hι.dist_eq] using hxy
  · simpa only [hι.dist_eq] using hxz
  · simpa only [hι.dist_eq] using hyz

/-- For a same-side distinct pair the two endpoint anchors contribute 2. -/
theorem lifted_baseline (S : α → Fin 6) (ε : ℝ) (s : Fin 6) (b : Fin 6 → Bool)
    (x y : α) (hside : side (S x) = side (S y)) (hne : S x ≠ S y)
    (hs : s = S x ∨ s = S y) :
    |liftedTest S ε s b x-liftedTest S ε s b y| = 2 := by
  rcases hs with hs|hs
  · subst s
    rw [lifted_anchor S ε (S x) b x rfl,
      lifted_companion S ε (S x) b y hside.symm (Ne.symm hne)]
    norm_num
  · subst s
    rw [lifted_companion S ε (S y) b x hside hne,
      lifted_anchor S ε (S y) b y rfl]
    norm_num

/-- Every lifted test is at least 1-ε on a cross-side pair. -/
theorem lifted_cross_all (S : α → Fin 6) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (s : Fin 6) (b : Fin 6 → Bool) (x y : α)
    (hside : side (S x) ≠ side (S y)) :
    1-ε ≤ |liftedTest S ε s b x-liftedTest S ε s b y| := by
  have htwo : ∀ a : Fin 6, side a = 0 ∨ side a = 1 := by decide
  have hs : side (S x) = side s ∨ side (S y) = side s := by
    rcases htwo (S x) with hx|hx <;> rcases htwo (S y) with hy|hy <;>
      rcases htwo s with hs|hs <;> omega
  rcases hs with hs|hs
  · exact cross_difference_ge_one_sub S ε hε hε1 s b x y hs
      (fun hy => hside (hs.trans hy.symm))
  · rw [abs_sub_comm]
    exact cross_difference_ge_one_sub S ε hε hε1 s b y x hs
      (fun hx => hside (hx.trans hs.symm))

/-- A common gap parameter to be used on every finite metric subset
is available from uniform convexity and the cross-side estimate. -/
theorem exists_uniform_gap_parameter (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [UniformConvexSpace V] (p : ℝ) (hp : 0 < p) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (1/3 : ℝ) < Real.rpow (1-ε) p ∧
      NoThreeNear (α := V) ε := by
  obtain ⟨η, hη, _, hη1, hηcross⟩ := exists_small_epsilon p 1 hp (by norm_num)
  obtain ⟨ε, hε, hε1, hεη, hpack⟩ :=
    K33Packing.exists_closedBall_packing_gap_lt (V := V) η hη
  have hcross : Real.rpow (1-η) p ≤ Real.rpow (1-ε) p :=
    Real.rpow_le_rpow (by linarith) (by linarith) hp.le
  exact ⟨ε, hε, hε1, hηcross.trans_le hcross, hpack⟩

theorem lifted_family_pointwise (S : α → Fin 6) (hS : Separated S)
    (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε) (hε1 : ε < 1)
    (hpack : NoThreeNear (α := α) ε) (x y : α) :
    gapConstant p ε * Real.rpow (graphDist (S x) (S y) : ℝ) p ≤
      (Fintype.card FamilyIndex : ℝ)⁻¹ * ∑ ω : FamilyIndex,
        Real.rpow |liftedTest S ε ω.1 ω.2 x-liftedTest S ε ω.1 ω.2 y| p := by
  classical
  let f : FamilyIndex → ℝ := fun ω =>
    Real.rpow |liftedTest S ε ω.1 ω.2 x-liftedTest S ε ω.1 ω.2 y| p
  change _ ≤ (Fintype.card FamilyIndex : ℝ)⁻¹ * ∑ ω : FamilyIndex, f ω
  have hf : ∀ ω, 0 ≤ f ω := fun _ => Real.rpow_nonneg (abs_nonneg _) _
  by_cases hxy : S x = S y
  · have hz : graphDist (S x) (S y) = 0 := by simp [graphDist, hxy]
    rw [hz, Nat.cast_zero]
    change gapConstant p ε * (0:ℝ)^p ≤ _
    rw [Real.zero_rpow hp.ne', mul_zero]
    exact mul_nonneg (by positivity : 0 ≤ (Fintype.card FamilyIndex : ℝ)⁻¹)
      (Finset.sum_nonneg (fun ω _ => hf ω))
  · by_cases hside : side (S x) = side (S y)
    · obtain ⟨s, hs, hfar⟩ := opposite_good_singleton S hS ε hpack x
      change side s ≠ side (S x) at hs
      have hsu : s ≠ S x := fun h => hs (congrArg side h)
      have hsv : s ≠ S y := fun h => hs ((congrArg side h).trans hside.symm)
      have hbaseline : ∀ ω ∈ baselineEvent (S x) (S y), Real.rpow 2 p ≤ f ω := by
        intro ω hω
        have ha : ω.1 = S x ∨ ω.1 = S y := (mem_baselineEvent (S x) (S y) ω).mp hω
        dsimp [f]
        rw [lifted_baseline S ε ω.1 ω.2 x y hside hxy ha]
      have hgood : ∀ ω ∈ goodEvent (S x) (S y) s, Real.rpow ε p ≤ f ω := by
        intro ω hω
        obtain ⟨hs', hb₁, hb₂⟩ := (mem_goodEvent (S x) (S y) s hxy ω).mp hω
        dsimp [f]
        rw [hs']
        rw [opposite_bit_event S ε hε.le s ω.2 x y hs.symm
          (fun h => hs (h.symm.trans hside.symm)) hb₁ hb₂ hfar]
      have hav := same_side_family_lower f (S x) (S y) s hxy hsu hsv p ε hf hbaseline hgood
      rw [graphDist_same hside hxy]
      change gapConstant p ε * Real.rpow 2 p ≤ _
      have h2p : 0 < Real.rpow 2 p := Real.rpow_pos_of_pos (by norm_num) _
      calc
        _ ≤ (1/3 + Real.rpow ε p/(24*Real.rpow 2 p))*Real.rpow 2 p :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) h2p.le
        _ = Real.rpow 2 p / 3 + Real.rpow ε p / 24 := by
          rw [add_mul, ← div_div, div_mul_cancel₀ _ h2p.ne']
          ring
        _ ≤ _ := hav
    · rw [graphDist_cross hside, Nat.cast_one]
      change gapConstant p ε * (1:ℝ)^p ≤ _
      rw [Real.one_rpow, mul_one]
      have hcross : ∀ ω, Real.rpow (1-ε) p ≤ f ω := by
        intro ω
        exact Real.rpow_le_rpow (by linarith)
          (lifted_cross_all S ε hε.le hε1.le ω.1 ω.2 x y hside) hp.le
      exact (min_le_right _ _).trans (family_average_ge_of_pointwise f _ hcross)

/-- For one packing parameter, all nonexpansive six-point-valued maps
on finite metric domains satisfy the asserted powered gap. -/
theorem finite_lifted_gap [Fintype α] (S : α → Fin 6) (hS : Separated S)
    (w : α → α → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε) (hε1 : ε < 1)
    (hcross : (1/3 : ℝ) < Real.rpow (1-ε) p)
    (hpack : NoThreeNear (α := α) ε) :
    finiteNumerator (fun x y => (graphDist (S x) (S y) : ℝ)) w p ≤
        (gapConstant p ε)⁻¹ * finiteDenominator dist w p ∧
      Real.rpow (gapConstant p ε) (-1/p) < Real.rpow 3 (1/p) := by
  let g : FamilyIndex → α → ℝ := fun ω => liftedTest S ε ω.1 ω.2
  exact weighted_gap_reduction dist (fun x y => (graphDist (S x) (S y) : ℝ)) w hw
    p ε hp hε hcross g
    (fun ω x y => liftedTest_contraction S hS ε hε.le hε1.le ω.1 ω.2 x y)
    (lifted_family_pointwise S hS p ε hp hε hε1 hpack)

/-- A strict uniform constant, depending only on the uniformly convex
space and p, for all finite metric domains isometrically embedded in
that space and every nonexpansive map to K₃,₃. -/
theorem exists_uniform_gap (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [UniformConvexSpace V] (p : ℝ) (hp : 0 < p) :
    ∃ c : ℝ, (1/3 : ℝ) < c ∧ Real.rpow c (-1/p) < Real.rpow 3 (1/p) ∧
      ∀ (α : Type*) [PseudoMetricSpace α] [Fintype α] (ι : α → V),
        Isometry ι → ∀ (S : α → Fin 6), Separated S →
          ∀ (w : α → α → ℝ), (∀ x y, 0 ≤ w x y) →
            finiteNumerator (fun x y => (graphDist (S x) (S y) : ℝ)) w p ≤
              c⁻¹ * finiteDenominator dist w p := by
  obtain ⟨ε, hε, hε1, hcross, hpack⟩ := exists_uniform_gap_parameter V p hp
  refine ⟨gapConstant p ε, gapConstant_gt_one_third p ε hε hcross,
    gap_inverse_root_lt p ε hp hε hcross, ?_⟩
  intro β _ _ ι hι S hS w hw
  exact (finite_lifted_gap S hS w hw p ε hp hε hε1 hcross
    (noThreeNear_of_isometry ι hι ε hpack)).1

end FarmerJohnson.K33
end

#print axioms FarmerJohnson.K33.noThreeNear_of_isometry
#print axioms FarmerJohnson.K33.lifted_baseline
#print axioms FarmerJohnson.K33.lifted_cross_all
#print axioms FarmerJohnson.K33.exists_uniform_gap_parameter
#print axioms FarmerJohnson.K33.lifted_family_pointwise
#print axioms FarmerJohnson.K33.finite_lifted_gap
#print axioms FarmerJohnson.K33.exists_uniform_gap
