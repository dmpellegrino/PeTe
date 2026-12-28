import FarmerJohnson.K33Definitions

/-! Weighted finite scalar tests on arbitrary finite domains and the
uniformly convex gap reduction. The construction of an appropriate
family of contractions is a separate theorem: the pointwise estimates
here are explicit hypotheses, not additional axioms. -/

noncomputable section
open scoped BigOperators

namespace FarmerJohnson.K33

variable {X J : Type*} [Fintype X] [Fintype J]

/-- Contractions described directly by their real-valued domain distance. -/
def FiniteScalarContraction (d : X → X → ℝ) (g : X → ℝ) : Prop :=
  ∀ x y : X, |g x-g y| ≤ d x y

/-- Weighted powered distances, either in the domain or after a pullback. -/
def finiteNumerator (r w : X → X → ℝ) (p : ℝ) : ℝ :=
  ∑ x : X, ∑ y : X, w x y * Real.rpow (r x y) p

/-- Powered increments of a real-valued scalar test. -/
def finiteScalarSum (w : X → X → ℝ) (p : ℝ) (g : X → ℝ) : ℝ :=
  ∑ x : X, ∑ y : X, w x y * Real.rpow |g x-g y| p

def finiteScalarValues (d w : X → X → ℝ) (p : ℝ) : Set ℝ :=
  Set.range (fun g : {g : X → ℝ // FiniteScalarContraction d g} =>
    finiteScalarSum w p g.val)

/-- The actual scalar supremum, not an assumed upper or lower bound. -/
def finiteDenominator (d w : X → X → ℝ) (p : ℝ) : ℝ :=
  sSup (finiteScalarValues d w p)

omit [Fintype X] in
theorem finiteZero_contraction (d : X → X → ℝ) (hd : ∀ x y, 0 ≤ d x y) :
    FiniteScalarContraction d (fun _ => 0) := by
  intro x y
  simpa using hd x y

theorem finiteScalarValues_nonempty (d w : X → X → ℝ) (p : ℝ)
    (hd : ∀ x y, 0 ≤ d x y) : (finiteScalarValues d w p).Nonempty :=
  ⟨_, ⟨⟨fun _ => 0, finiteZero_contraction d hd⟩, rfl⟩⟩

theorem finiteScalarSum_le_numerator (d w : X → X → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (p : ℝ) (hp : 0 ≤ p)
    (g : X → ℝ) (hg : FiniteScalarContraction d g) :
    finiteScalarSum w p g ≤ finiteNumerator d w p := by
  unfold finiteScalarSum finiteNumerator
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) (hg x y) hp) (hw x y)

theorem finiteScalarValues_bddAbove (d w : X → X → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (p : ℝ) (hp : 0 ≤ p) :
    BddAbove (finiteScalarValues d w p) := by
  refine ⟨finiteNumerator d w p, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact finiteScalarSum_le_numerator d w hw p hp g.val g.property

theorem finiteDenominator_ge_scalar (d w : X → X → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (p : ℝ) (hp : 0 ≤ p)
    (g : X → ℝ) (hg : FiniteScalarContraction d g) :
    finiteScalarSum w p g ≤ finiteDenominator d w p :=
  le_csSup (finiteScalarValues_bddAbove d w hw p hp) ⟨⟨g, hg⟩, rfl⟩

theorem finiteDenominator_nonneg (d w : X → X → ℝ)
    (hd : ∀ x y, 0 ≤ d x y) (hw : ∀ x y, 0 ≤ w x y)
    (p : ℝ) (hp : 0 ≤ p) : 0 ≤ finiteDenominator d w p := by
  have hn : 0 ≤ finiteScalarSum w p (fun _ => 0) := by
    unfold finiteScalarSum
    exact Finset.sum_nonneg (fun x _ => Finset.sum_nonneg
      (fun y _ => mul_nonneg (hw x y) (Real.rpow_nonneg (abs_nonneg _) _)))
  exact hn.trans (finiteDenominator_ge_scalar d w hw p hp _
    (finiteZero_contraction d hd))

/-- Interchange of the two domain sums with the finite test family. -/
theorem finite_family_sum_swap (w : X → X → ℝ) (p : ℝ)
    (g : J → X → ℝ) :
    (∑ x : X, ∑ y : X, ∑ j : J, w x y * Real.rpow |g j x-g j y| p) =
      ∑ j : J, finiteScalarSum w p (g j) := by
  unfold finiteScalarSum
  calc
    _ = ∑ x : X, ∑ j : J, ∑ y : X, w x y * Real.rpow |g j x-g j y| p := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

/-- A finite family of contractions with the stated pointwise estimate
forces the same weighted lower estimate for the actual scalar supremum. -/
theorem denominator_ge_of_finite_family [Nonempty J]
    (d r w : X → X → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (p : ℝ) (hp : 0 ≤ p) (c : ℝ)
    (g : J → X → ℝ) (hg : ∀ j, FiniteScalarContraction d (g j))
    (hpoint : ∀ x y, c*Real.rpow (r x y) p ≤
      (Fintype.card J : ℝ)⁻¹ * ∑ j : J, Real.rpow |g j x-g j y| p) :
    c*finiteNumerator r w p ≤ finiteDenominator d w p := by
  have hcard : (Fintype.card J : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos : 0 < Fintype.card J))
  have hcardInv : 0 ≤ (Fintype.card J : ℝ)⁻¹ := by positivity
  calc
    _ = ∑ x : X, ∑ y : X, w x y * (c*Real.rpow (r x y) p) := by
      unfold finiteNumerator
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ ≤ ∑ x : X, ∑ y : X, w x y *
        ((Fintype.card J : ℝ)⁻¹ * ∑ j : J, Real.rpow |g j x-g j y| p) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (hpoint x y) (hw x y)
    _ = (Fintype.card J : ℝ)⁻¹ *
        (∑ x : X, ∑ y : X, ∑ j : J, w x y * Real.rpow |g j x-g j y| p) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (Fintype.card J : ℝ)⁻¹ * ∑ j : J, finiteScalarSum w p (g j) := by
      rw [finite_family_sum_swap]
    _ ≤ (Fintype.card J : ℝ)⁻¹ * ∑ _j : J, finiteDenominator d w p :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun j _ => finiteDenominator_ge_scalar d w hw p hp _ (hg j)))
        hcardInv
    _ = finiteDenominator d w p := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- The powered weighted upper bound, with inverse constant, follows
without dividing by any possibly zero scalar denominator. -/
theorem finite_family_powered_bound [Nonempty J]
    (d r w : X → X → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (p : ℝ) (hp : 0 ≤ p) (c : ℝ) (hc : 0 < c)
    (g : J → X → ℝ) (hg : ∀ j, FiniteScalarContraction d (g j))
    (hpoint : ∀ x y, c*Real.rpow (r x y) p ≤
      (Fintype.card J : ℝ)⁻¹ * ∑ j : J, Real.rpow |g j x-g j y| p) :
    finiteNumerator r w p ≤ c⁻¹ * finiteDenominator d w p := by
  have h := denominator_ge_of_finite_family d r w hw p hp c g hg hpoint
  calc
    _ ≤ finiteDenominator d w p/c :=
      (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using h)
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

/-- The exact improved constant in the manuscript. -/
def gapConstant (p ε : ℝ) : ℝ :=
  min (1/3 + Real.rpow ε p/(24*Real.rpow 2 p))
    (Real.rpow (1-ε) p)

/-- Strictness needs only a positive gain on the same side and the
required lower bound on the cross-side increment. -/
theorem gapConstant_gt_one_third (p ε : ℝ) (hε : 0 < ε)
    (hcross : (1/3 : ℝ) < Real.rpow (1-ε) p) :
    (1/3 : ℝ) < gapConstant p ε := by
  unfold gapConstant
  apply lt_min _ hcross
  have hp : 0 < Real.rpow ε p := Real.rpow_pos_of_pos hε _
  have hden : 0 < 24*Real.rpow 2 p := by
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  linarith [div_pos hp hden]

/-- The inverse rooted gap is strictly below the exact norm of the
identity on K₃,₃. -/
theorem inverse_root_lt_three (p c : ℝ) (hp : 0 < p) (hc : (1/3 : ℝ) < c) :
    Real.rpow c (-1/p) < Real.rpow 3 (1/p) := by
  have hn : -(1/p) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hp)
  calc
    _ = Real.rpow c (-(1/p)) := by ring_nf
    _ < Real.rpow (1/3 : ℝ) (-(1/p)) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) hc hn
    _ = _ := by
      change (1/3 : ℝ)^(-(1/p)) = (3 : ℝ)^(1/p)
      rw [Real.rpow_neg (by norm_num : 0 ≤ (1/3 : ℝ)),
        ← Real.inv_rpow (by norm_num : 0 ≤ (1/3 : ℝ))]
      norm_num

theorem gap_inverse_root_lt (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hcross : (1/3 : ℝ) < Real.rpow (1-ε) p) :
    Real.rpow (gapConstant p ε) (-1/p) < Real.rpow 3 (1/p) :=
  inverse_root_lt_three p _ hp (gapConstant_gt_one_third p ε hε hcross)

/-- Given any positive packing margin δ, choose a strictly smaller
epsilon with the necessary cross-side condition. This explicit choice
does not invoke a continuity or limiting argument. -/
theorem exists_small_epsilon (p δ : ℝ) (hp : 0 < p) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε < 1 ∧ (1/3 : ℝ) < Real.rpow (1-ε) p := by
  let t : ℝ := (1/2 : ℝ)^(1/p)
  have ht0 : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht1 : t < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hp)
  let ε := min (δ/2) (1-t)
  have he0 : 0 < ε := lt_min (by linarith) (sub_pos.mpr ht1)
  have hep : ε ≤ δ/2 := min_le_left _ _
  have het : ε ≤ 1-t := min_le_right _ _
  have hpow : t^p = (1/2 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (1/2 : ℝ))]
    rw [show (1/p)*p=1 by field_simp [hp.ne'], Real.rpow_one]
  have hbase : t ≤ 1-ε := by linarith
  have hcross := Real.rpow_le_rpow ht0.le hbase hp.le
  change t^p ≤ (1-ε)^p at hcross
  rw [hpow] at hcross
  refine ⟨ε, he0, by linarith, by linarith, ?_⟩
  change (1/3 : ℝ) < (1-ε)^p
  exact (show (1/3 : ℝ) < 1/2 by norm_num).trans_le hcross

/-- Actual reduction of the manuscript's improved pointwise test to a
weighted strict inequality; constructing that test family is separate. -/
theorem weighted_gap_reduction [Nonempty J]
    (d r w : X → X → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hcross : (1/3 : ℝ) < Real.rpow (1-ε) p)
    (g : J → X → ℝ) (hg : ∀ j, FiniteScalarContraction d (g j))
    (hpoint : ∀ x y, gapConstant p ε*Real.rpow (r x y) p ≤
      (Fintype.card J : ℝ)⁻¹ * ∑ j : J, Real.rpow |g j x-g j y| p) :
    finiteNumerator r w p ≤ (gapConstant p ε)⁻¹*finiteDenominator d w p ∧
      Real.rpow (gapConstant p ε) (-1/p) < Real.rpow 3 (1/p) := by
  have hc := gapConstant_gt_one_third p ε hε hcross
  exact ⟨finite_family_powered_bound d r w hw p hp.le _ (by linarith) g hg hpoint,
    gap_inverse_root_lt p ε hp hε hcross⟩

end FarmerJohnson.K33

#print axioms FarmerJohnson.K33.finiteZero_contraction
#print axioms FarmerJohnson.K33.finiteScalarValues_nonempty
#print axioms FarmerJohnson.K33.finiteScalarSum_le_numerator
#print axioms FarmerJohnson.K33.finiteScalarValues_bddAbove
#print axioms FarmerJohnson.K33.finiteDenominator_ge_scalar
#print axioms FarmerJohnson.K33.finiteDenominator_nonneg
#print axioms FarmerJohnson.K33.finite_family_sum_swap
#print axioms FarmerJohnson.K33.denominator_ge_of_finite_family
#print axioms FarmerJohnson.K33.finite_family_powered_bound
#print axioms FarmerJohnson.K33.gapConstant_gt_one_third
#print axioms FarmerJohnson.K33.inverse_root_lt_three
#print axioms FarmerJohnson.K33.gap_inverse_root_lt
#print axioms FarmerJohnson.K33.exists_small_epsilon
#print axioms FarmerJohnson.K33.weighted_gap_reduction

end
