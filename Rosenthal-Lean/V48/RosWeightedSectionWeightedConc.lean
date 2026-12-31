import RosWeightedSectionWeightedMGF
open Finset
namespace RosWeighted
noncomputable section
theorem section_weighted_square_concentration (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ) (u : Fin k → ℝ) (a : Fin n → ℝ) (R : ℝ),
      (∑ i, a i) ≤ R → (∑ i, u i^2 = 1) → (∀ i, 0 ≤ a i) → (∀ i, a i ≤ 1) →
      RosUnion.mass (univ.filter fun ω : Fin n → (Fin k → Bool) =>
        (∑ i, a i)+δ*R ≤ ∑ i, a i*(RosKh.S u (ω i))^2) ≤ Real.exp (-c*R) ∧
      RosUnion.mass (univ.filter fun ω : Fin n → (Fin k → Bool) =>
        (∑ i, a i*(RosKh.S u (ω i))^2) ≤ (∑ i, a i)-δ*R) ≤ Real.exp (-c*R) := by
  obtain ⟨C,hC,hmgf⟩ := section_square_refined_mgf
  let t := min (1/16) (δ/(2*C))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1/16 := min_le_left _ _
  have htδ : C*t ≤ δ/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*C)).1 (min_le_right (1/16:ℝ) (δ/(2*C)))
    change t*(2*C) ≤ δ at hh
    nlinarith
  refine ⟨δ*t/2,by positivity,?_⟩
  intro k n u a R hSR hu ha ha1
  let S := ∑ i, a i
  have hS : 0 ≤ S := sum_nonneg fun _ _ => ha _
  have hs2 : ∑ i, (a i)^2 ≤ S := sum_le_sum fun i _ => by nlinarith [ha i,ha1 i]
  have ht2 (i : Fin n) : 0 ≤ t*a i := mul_nonneg ht.le (ha i)
  have ht3 (i : Fin n) : t*a i ≤ 1/16 := (mul_le_mul_of_nonneg_left (ha1 i) ht.le).trans (by simpa using ht1)
  let f := fun (i : Fin n) (ε : Fin k → Bool) => t*a i*(RosKh.S u ε)^2
  let F := fun ω : Fin n → (Fin k → Bool) => ∑ i, f i (ω i)
  have hP : finiteMean (fun ω => Real.exp (F ω)) ≤ Real.exp (t*S + C*t^2*S) := by
    rw [frame_product_mgf f]
    calc
      _ ≤ ∏ i, Real.exp (t*a i + C*(t*a i)^2) := by
        apply prod_le_prod
        · intro i hi; unfold finiteMean; positivity
        · exact fun i _ => (hmgf (t*a i) (ht2 i) (ht3 i) k u hu).1
      _ ≤ _ := by
        rw [← Real.exp_sum]
        apply Real.exp_le_exp.mpr
        simp_rw [mul_pow,← mul_assoc, sum_add_distrib,← mul_sum]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hs2 (by positivity)) _
  have hM : finiteMean (fun ω => Real.exp (-F ω)) ≤ Real.exp (-t*S + C*t^2*S) := by
    have he (ω : Fin n → (Fin k → Bool)) : -F ω = ∑ i, -(f i (ω i)) := by simp [F]
    simp_rw [he]
    rw [frame_product_mgf (fun i ε => -f i ε)]
    calc
      _ ≤ ∏ i, Real.exp (-t*a i + C*(t*a i)^2) := by
        apply prod_le_prod
        · intro i hi; unfold finiteMean; positivity
        · intro i hi
          simpa [f,neg_mul] using (hmgf (t*a i) (ht2 i) (ht3 i) k u hu).2
      _ ≤ _ := by
        rw [← Real.exp_sum]
        apply Real.exp_le_exp.mpr
        simp_rw [mul_pow,← mul_assoc, sum_add_distrib,← mul_sum]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hs2 (by positivity)) _
  have hbudget : C*t^2*S ≤ δ*t*R/2 := by
    have h := mul_le_mul_of_nonneg_right htδ (mul_nonneg ht.le hS)
    have h2 := mul_le_mul_of_nonneg_left hSR (mul_nonneg hδ.le ht.le)
    nlinarith
  constructor
  · have h := finite_exp_markov F (t*((S+δ*R))) (t*S+C*t^2*S) hP
    have heq : (univ.filter fun ω : Fin n → (Fin k → Bool) =>
        (S+δ*R) ≤ ∑ i,a i*(RosKh.S u (ω i))^2) = univ.filter fun ω => t*((S+δ*R)) ≤ F ω := by
      ext ω
      simp only [mem_filter,mem_univ,true_and,F,f,mul_assoc,← mul_sum]
      exact (mul_le_mul_left ht).symm
    change RosUnion.mass (univ.filter fun ω : Fin n → (Fin k → Bool) => (S+δ*R) ≤ _) ≤ _
    rw [heq]
    exact h.trans (Real.exp_le_exp.mpr (by nlinarith))
  · have h := finite_exp_markov (fun ω => -F ω) (-(t*((S-δ*R)))) (-t*S+C*t^2*S) hM
    have heq : (univ.filter fun ω : Fin n → (Fin k → Bool) =>
        (∑ i,a i*(RosKh.S u (ω i))^2) ≤ (S-δ*R)) = univ.filter fun ω => -(t*((S-δ*R))) ≤ -F ω := by
      ext ω
      simp only [mem_filter,mem_univ,true_and,F,f,mul_assoc,← mul_sum,neg_le_neg_iff]
      exact (mul_le_mul_left ht).symm
    change RosUnion.mass (univ.filter fun ω : Fin n → (Fin k → Bool) => _ ≤ (S-δ*R)) ≤ _
    rw [heq]
    exact h.trans (Real.exp_le_exp.mpr (by nlinarith))
#print axioms section_weighted_square_concentration
end
end RosWeighted
