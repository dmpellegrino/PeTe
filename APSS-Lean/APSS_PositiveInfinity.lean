module
public import APSS_PositiveFactor
public section
open scoped BigOperators
namespace APSS

/-- Infinity endpoint of positive factorization, with zero rows allowed.
The coefficient M is the output b-power at the all-ones input. -/
theorem positive_factor_infty {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ι → κ → ℝ) (b c : ℝ) (hb : 0 < b) (hc : 1 ≤ c) (hbc : b ≤ c)
    (hB : ∀ i j, 0 ≤ B i j)
    (hM : 0 < ∑ i, (∑ j, B i j)^b) :
    ∃ π : ι → κ → ℝ, (∀ i j, 0 ≤ π i j) ∧ (∑ i, ∑ j, π i j = 1) ∧
      ∀ (Z : ι → κ → ℝ) (w : κ → ℝ), (∀ j, |w j| ≤ 1) →
        (∑ i, |∑ j, B i j*Z i j*w j|^b) ≤
          (∑ i, (∑ j, B i j)^b)*(∑ i, ∑ j, π i j*|Z i j|^c)^(b/c) := by
  let y : ι → ℝ := fun i => ∑ j, B i j
  let M : ℝ := ∑ i, y i^b
  change 0 < M at hM
  let π : ι → κ → ℝ := fun i j => B i j*y i^(b-1)/M
  let ν : ι → ℝ := fun i => y i^b/M
  have hy (i : ι) : 0 ≤ y i := Finset.sum_nonneg fun j _ => hB i j
  have hz (i : ι) (h : y i = 0) (j : κ) : B i j = 0 := by
    have hs := Finset.single_le_sum (f := B i) (fun k _ => hB i k) (Finset.mem_univ j)
    change B i j ≤ y i at hs
    rw [h] at hs
    exact le_antisymm hs (hB i j)
  have hp (i : ι) (j : κ) : 0 ≤ π i j :=
    div_nonneg (mul_nonneg (hB i j) (Real.rpow_nonneg (hy i) _)) hM.le
  have hr (i : ι) : ∑ j, π i j = ν i := by
    by_cases h : y i = 0
    · simp [π, ν, h, hz i h, Real.zero_rpow hb.ne']
    · simp only [π, ν, ← Finset.sum_div, ← Finset.sum_mul]
      change y i*y i^(b-1)/M = y i^b/M
      rw [mul_comm (y i), ← Real.rpow_add_one h]
      congr 2
      ring
  have hn : ∑ i, ν i = 1 := by
    simp only [ν, ← Finset.sum_div]
    exact div_self hM.ne'
  refine ⟨π, hp, ?_, ?_⟩
  · simp_rw [hr]
    exact hn
  · intro Z w hw
    have H := weighted_multiplier_power_infty π ν w Z b c hb hc hbc hp hr hn hw
    have he (i : ι) : M*(ν i * |∑ j, π i j/ν i*(Z i j*w j)|^b) =
        |∑ j, B i j*Z i j*w j|^b := by
      by_cases h : y i = 0
      · simp [ν, h, hz i h, Real.zero_rpow hb.ne']
      · have h' : 0 < y i := lt_of_le_of_ne (hy i) (Ne.symm h)
        have hpow : 0 < y i^b := Real.rpow_pos_of_pos h' _
        have he' (j : κ) : π i j/ν i*(Z i j*w j) = (B i j*Z i j*w j)/y i := by
          simp only [π, ν, Real.rpow_sub_one h]
          field_simp [hM.ne', hpow.ne', h]
        simp_rw [he', ← Finset.sum_div, abs_div, abs_of_pos h']
        rw [Real.div_rpow (abs_nonneg _) (hy i)]
        dsimp [ν]
        field_simp [hM.ne', hpow.ne']
    have H' := mul_le_mul_of_nonneg_left H hM.le
    rw [Finset.mul_sum] at H'
    simp_rw [he] at H'
    exact H'

/-- Infinity endpoint including the zero matrix, on nonempty index sets. -/
theorem positive_factor_infty_all {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (B : ι → κ → ℝ) (b c : ℝ)
    (hb : 0 < b) (hc : 1 ≤ c) (hbc : b ≤ c) (hB : ∀ i j, 0 ≤ B i j) :
    ∃ π : ι → κ → ℝ, (∀ i j, 0 ≤ π i j) ∧ (∑ i, ∑ j, π i j = 1) ∧
      ∀ (Z : ι → κ → ℝ) (w : κ → ℝ), (∀ j, |w j| ≤ 1) →
        (∑ i, |∑ j, B i j*Z i j*w j|^b) ≤
          (∑ i, (∑ j, B i j)^b)*(∑ i, ∑ j, π i j*|Z i j|^c)^(b/c) := by
  classical
  let M : ℝ := ∑ i, (∑ j, B i j)^b
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (Finset.sum_nonneg fun j _ => hB i j) _
  by_cases hz : M = 0
  · have hzero (i : ι) (j : κ) : B i j = 0 := by
      have H := Finset.single_le_sum (f := fun l => (∑ k, B l k)^b)
        (fun l _ => Real.rpow_nonneg (Finset.sum_nonneg fun k _ => hB l k) _)
        (Finset.mem_univ i)
      change _ ≤ M at H
      rw [hz] at H
      by_contra hne
      have hp := lt_of_le_of_ne (hB i j) (Ne.symm hne)
      have hs := hp.trans_le (Finset.single_le_sum (f := B i)
        (fun k _ => hB i k) (Finset.mem_univ j))
      have hp' := Real.rpow_pos_of_pos hs b
      linarith
    let i₀ : ι := Classical.choice inferInstance
    let j₀ : κ := Classical.choice inferInstance
    refine ⟨fun i j => if i=i₀ then (if j=j₀ then 1 else 0) else 0, ?_, ?_, ?_⟩
    · intro i j
      by_cases hi : i=i₀ <;> by_cases hj : j=j₀ <;> simp [hi,hj]
    · simp
    · intro Z w hw
      simp [hzero, Real.zero_rpow hb.ne']
  · exact positive_factor_infty B b c hb hc hbc hB (lt_of_le_of_ne hM (Ne.symm hz))

#print axioms positive_factor_infty
#print axioms positive_factor_infty_all
end APSS
