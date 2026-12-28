module
public import APSS_ConnectedMassHolder
public section
open scoped BigOperators
namespace APSS

/-- Scale separation absorbs the support degree. This is the scalar estimate
for the far windows of the connected mass lemma. -/
theorem far_scale_product_le {α β p v q t u : ℝ}
    (hp : 0 < p) (hv : 0 < v) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β)
    (hu : 0 ≤ u) (hpv : 1 ≤ 1/p+1/v) (hqt : 2*q ≤ 4*t/v)
    (hsep : β ≤ Real.exp (-4*t*u)*α) :
    α^(1/p)*β^(1/v) ≤ Real.exp (-2*q*u)*α := by
  have hβ' := Real.rpow_le_rpow hβ hsep (show 0 ≤ 1/v by positivity)
  have hexp : Real.exp (-4*t*u)^(1/v) ≤ Real.exp (-2*q*u) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_right hqt hu
    rw [show -4*t*u*(1/v) = -(4*t/v)*u by ring]
    nlinarith
  have hα' : α^(1/p+1/v) ≤ α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
      hα hα1 (by norm_num : (0:ℝ) ≤ 1) hpv
  calc
    _ ≤ α^(1/p)*(Real.exp (-4*t*u)*α)^(1/v) :=
      mul_le_mul_of_nonneg_left hβ' (Real.rpow_nonneg hα _)
    _ = Real.exp (-4*t*u)^(1/v)*α^(1/p+1/v) := by
      rw [Real.mul_rpow (Real.exp_pos _).le hα, Real.rpow_add_of_nonneg hα (by positivity) (by positivity)]
      ring
    _ ≤ _ := mul_le_mul hexp hα' (Real.rpow_nonneg hα _) (Real.exp_pos _).le

/-- All far-window terms with the first vector's mass dominant are bounded by
the common entry bound, using only the actual column support counts. -/
theorem far_column_mass {m n : ℕ} (B M : Fin m → Fin n → ℝ)
    (α : Fin n → ℝ) (β : Fin m → ℝ) {p v q t u V : ℝ}
    (hp : 0 < p) (hv : 0 < v) (hu : 0 ≤ u)
    (hpv : 1 ≤ 1/p+1/v) (hqt : 2*q ≤ 4*t/v)
    (hα : ∀ j, 0 ≤ α j) (hβ : ∀ i, 0 ≤ β i)
    (hs : ∑ j, α j ≤ 1)
    (hV : 0 ≤ V) (hM : ∀ i j, |M i j| ≤ V)
    (hcol : ∀ j, ((columnSupport B j).card : ℝ) ≤ Real.exp (2*q*u)) :
    ∑ j, ∑ i ∈ (columnSupport B j).filter (fun i => β i ≤ Real.exp (-4*t*u)*α j),
      |M i j| * (α j)^(1/p) * (β i)^(1/v) ≤ V := by
  classical
  have hα1 (j : Fin n) : α j ≤ 1 :=
    (Finset.single_le_sum (fun k _ => hα k) (Finset.mem_univ j)).trans hs
  calc
    _ ≤ ∑ j, ∑ i ∈ (columnSupport B j).filter (fun i => β i ≤ Real.exp (-4*t*u)*α j),
        V*Real.exp (-2*q*u)*α j := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul (hM i j) (far_scale_product_le hp hv (hα j) (hα1 j) (hβ i)
        hu hpv hqt (Finset.mem_filter.mp hi).2) (mul_nonneg (Real.rpow_nonneg (hα j) _) (Real.rpow_nonneg (hβ i) _)) hV
    _ ≤ ∑ j, (Real.exp (2*q*u)) * (V*Real.exp (-2*q*u)*α j) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg hV (Real.exp_pos _).le) (hα j))
      have hc : (((columnSupport B j).filter (fun i => β i ≤ Real.exp (-4*t*u)*α j)).card : ℝ) ≤ (columnSupport B j).card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      exact hc.trans (hcol j)
    _ = V*∑ j, α j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have he : Real.exp (2*q*u)*Real.exp (-2*q*u) = 1 := by
        rw [← Real.exp_add,show 2*q*u + -2*q*u=0 by ring,Real.exp_zero]
      calc
        _ = V*(Real.exp (2*q*u)*Real.exp (-2*q*u))*α j := by ring
        _ = _ := by rw [he,mul_one]
    _ ≤ V := mul_le_of_le_one_right hV hs

#print axioms far_scale_product_le
#print axioms far_column_mass
end APSS
