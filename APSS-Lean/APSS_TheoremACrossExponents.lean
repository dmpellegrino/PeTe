import APSS_TheoremACrossInterpolation
import APSS_TheoremACrossHeavyIntegral

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

/-- All exponent identities used in the crossing proof, including the exact
moment r=max(2,(1/q−1/p)⁻¹). -/
theorem cross_exact_exponents {p q : ℝ} (hq : 1 < q) (hq2 : q < 2) (hp : 2 < p) :
    let a := 1/2-1/p
    let b := 1/q-1/2
    let s := p/(p-1)
    let t := q/(q-1)
    let u := (1/q-1/p)⁻¹
    let r := absorptionExponent p q
    0 < a ∧ 0 < b ∧ 1 < s ∧ s < 2 ∧ 2 < t ∧
      0 < u ∧ 2 ≤ r ∧ u ≤ r ∧ s < t ∧ s < r ∧
      a*s+s/2=1 ∧ 2*b+2/t=1 ∧ 2/p+2*a=1 ∧
      (2/p)*b*u+2*a*u/q=1 ∧ (u/s).HolderConjugate (t/s) ∧ r*b ≤ 1 := by
  dsimp
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hpa : 0 < 1/2-1/p := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ hp0).2 (by linarith)
  have hqb : 0 < 1/q-1/2 := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ hq0).2 (by linarith)
  have hg : 0 < 1/q-1/p := sub_pos.mpr (div_lt_div_of_pos_left zero_lt_one hq0 (by linarith))
  have hs1 : 1 < p/(p-1) := (lt_div_iff₀ hp1).2 (by linarith)
  have hs2 : p/(p-1) < 2 := (div_lt_iff₀ hp1).2 (by linarith)
  have ht2 : 2 < q/(q-1) := (lt_div_iff₀ hq1).2 (by linarith)
  have hr2 : 2 ≤ absorptionExponent p q := le_max_left _ _
  have hru : (1/q-1/p)⁻¹ ≤ absorptionExponent p q := le_max_right _ _
  have hu0 := inv_pos.mpr hg
  have hs0 := zero_lt_one.trans hs1
  have ht0 := (by norm_num : (0:ℝ)<2).trans ht2
  have hα : (1/2-1/p)*(p/(p-1))+(p/(p-1))/2=1 := by field_simp; ring
  have hβ : 2*(1/q-1/2)+2/(q/(q-1))=1 := by field_simp; ring
  have hgap : (2/p)*(1/q-1/2)*(1/q-1/p)⁻¹+2*(1/2-1/p)*(1/q-1/p)⁻¹/q=1 := by
    have hne : -q+p ≠ 0 := by linarith
    field_simp [hne]
    <;> ring_nf <;> field_simp [hne] <;> ring
  have hst : p/(p-1) < q/(q-1) := hs2.trans ht2
  have hsu : p/(p-1) < (1/q-1/p)⁻¹ := by
    rw [← one_div]
    apply (lt_div_iff₀ hg).2
    have hI : p/(p-1)*(1/q-1/p)= (p-q)/(q*(p-1)) := by field_simp
    rw [hI]
    apply (div_lt_iff₀ (mul_pos hq0 hp1)).2
    nlinarith
  have hh : ((1/q-1/p)⁻¹/(p/(p-1))).HolderConjugate ((q/(q-1))/(p/(p-1))) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hs0).2 hsu,?_⟩
    field_simp
    <;> ring
  have hbr : absorptionExponent p q*(1/q-1/2) ≤ 1 := by
    unfold absorptionExponent
    rw [max_mul_of_nonneg _ _ hqb.le]
    apply max_le
    · have H : 1/q ≤ 1 := (div_le_iff₀ hq0).2 (by linarith)
      linarith
    · rw [← one_div,div_mul_eq_mul_div,one_mul]
      apply (div_le_iff₀ hg).2
      linarith
  exact ⟨hpa,hqb,hs1,hs2,ht2,hu0,hr2,hru,hst,hs2.trans_le hr2,hα,hβ,by ring,hgap,hh,hbr⟩

#print axioms cross_exact_exponents
end
end APSS
