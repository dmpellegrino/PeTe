import FarmerJohnson.GeneralSummingExactNorm

/-! A finite probability distribution of scalar contractions giving a
pointwise distance domination yields a Lipschitz 1-summing bound. -/
open scoped BigOperators
namespace FarmerJohnson.Summing
variable {α β J : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] [Fintype J]

theorem admissible_one_of_finite_domination (T : α → β) (C : ℝ)
    (hC : 0 ≤ C) (μ : J → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    (hprob : ∑ j, μ j = 1) (g : J → α → ℝ)
    (hg : ∀ j, LipschitzWith 1 (g j))
    (hdom : ∀ x y, dist (T x) (T y) ≤
      C * ∑ j, μ j * |g j x-g j y|) :
    Admissible T 1 C := by
  intro k u v w hw
  have hr (r : ℝ) : Real.rpow r 1 = r := Real.rpow_one r
  have hφ : (fun r : ℝ => Real.rpow r 1) = id := by
    funext r
    exact hr r
  change Real.rpow (poweredNumerator T u v w 1) (1/1) ≤
    C * sSup (scalarValues u v w 1 (fun r => Real.rpow r (1/1)))
  rw [one_div_one, hr, hφ]
  change poweredNumerator T u v w 1 ≤ C * poweredDenominator u v w 1
  have hb := scalarValues_bddAbove u v w hw 1 (by norm_num) id (fun _ _ _ h => h)
  have hge (j : J) : poweredScalarSum u v w 1 (g j) ≤ poweredDenominator u v w 1 :=
    le_csSup hb ⟨⟨g j,hg j⟩,rfl⟩
  calc
    _ = ∑ i, w i * dist (T (u i)) (T (v i)) := by
      simp [poweredNumerator]
    _ ≤ ∑ i, w i * (C * ∑ j, μ j * |g j (u i)-g j (v i)|) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdom _ _) (hw i)
    _ = C * ∑ j, μ j * poweredScalarSum u v w 1 (g j) := by
      simp only [poweredScalarSum, hr, Finset.mul_sum]
      calc
        _ = ∑ i, ∑ j, C * (μ j * (w i * |g j (u i)-g j (v i)|)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := Finset.sum_comm
    _ ≤ C * ∑ j, μ j * poweredDenominator u v w 1 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hge j) (hμ j)) hC
    _ = _ := by rw [← Finset.sum_mul, hprob, one_mul]

theorem piLExtended_one_le_of_finite_domination (T : α → β) (C : ℝ)
    (hC : 0 ≤ C) (μ : J → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    (hprob : ∑ j, μ j = 1) (g : J → α → ℝ)
    (hg : ∀ j, LipschitzWith 1 (g j))
    (hdom : ∀ x y, dist (T x) (T y) ≤
      C * ∑ j, μ j * |g j x-g j y|) :
    piLExtended T 1 ≤ ENNReal.ofReal C :=
  piLExtended_le_of_admissible T 1 C hC
    (admissible_one_of_finite_domination T C hC μ hμ hprob g hg hdom)

end FarmerJohnson.Summing

#print axioms FarmerJohnson.Summing.admissible_one_of_finite_domination
#print axioms FarmerJohnson.Summing.piLExtended_one_le_of_finite_domination
