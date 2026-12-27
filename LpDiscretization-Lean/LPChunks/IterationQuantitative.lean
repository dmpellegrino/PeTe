import LPChunks.IterationScale

namespace PTIterationScale

noncomputable section

/-- Choose the cutoff constant independently of the tolerance and rank. -/
theorem iteration_uniform_constant (K gamma : ℝ)
    (_hK : 0 ≤ K) (hg : 0 < gamma) :
    ∃ B : ℝ, 1 ≤ B ∧ K ≤ (1-(27/32 : ℝ)^gamma)/2*B^gamma := by
  let q : ℝ := (27/32 : ℝ)^gamma
  have hq : q < 1 := (support_power_ratio gamma hg).2
  let L : ℝ := max 1 (2*K/(1-q))
  have hL : 1 ≤ L := le_max_left _ _
  let B : ℝ := L^(1/gamma)
  have hB : 1 ≤ B := Real.one_le_rpow hL (by positivity)
  have hpow : B^gamma = L := by
    unfold B
    rw [← Real.rpow_mul (show 0 ≤ L by linarith only [hL]),
      div_mul_cancel₀ _ hg.ne', Real.rpow_one]
  refine ⟨B,hB,?_⟩
  change K ≤ (1-q)/2*B^gamma
  rw [hpow]
  have hdiv : 2*K/(1-q) ≤ L := le_max_right _ _
  have h := (div_le_iff₀ (sub_pos.mpr hq)).mp hdiv
  nlinarith only [h]

#print axioms iteration_uniform_constant

/-- Quantitative error estimate at every nonterminal support size.
Here D is the dimension scale (8*n^(p/2) in the manuscript). -/
theorem iteration_cutoff_error (K B D T N eta gamma : ℝ)
    (_hK : 0 ≤ K) (hB : 1 ≤ B) (hD : 0 < D)
    (hN : 0 < N) (hT : 0 ≤ T) (heta : 0 < eta) (hg : 0 < gamma)
    (hconst : K ≤ (1-(27/32 : ℝ)^gamma)/2*B^gamma)
    (hcut : B*D/eta^(1/gamma) ≤ T) :
    K*(N/D)^(-gamma) ≤ eta/2*(1-(27/32 : ℝ)^gamma)*(T/N)^gamma := by
  let q : ℝ := (27/32 : ℝ)^gamma
  have hq : q < 1 := (support_power_ratio gamma hg).2
  have hB0 : 0 ≤ B := by linarith only [hB]
  have hE : 0 < eta^(1/gamma) := Real.rpow_pos_of_pos heta _
  have hEp : (eta^(1/gamma))^gamma = eta := by
    rw [← Real.rpow_mul heta.le, div_mul_cancel₀ _ hg.ne', Real.rpow_one]
  have hc := Real.rpow_le_rpow (div_nonneg (mul_nonneg hB0 hD.le) hE.le) hcut hg.le
  rw [Real.div_rpow (mul_nonneg hB0 hD.le) hE.le,
    Real.mul_rpow hB0 hD.le,hEp] at hc
  have hmass := (div_le_iff₀ heta).mp hc
  have hNpow : 0 < N^gamma := Real.rpow_pos_of_pos hN _
  have hDpow : 0 < D^gamma := Real.rpow_pos_of_pos hD _
  have hinv : (N/D)^(-gamma) = D^gamma/N^gamma := by
    rw [Real.rpow_neg (div_nonneg hN.le hD.le),
      Real.div_rpow hN.le hD.le, inv_div]
  change K ≤ (1-q)/2*B^gamma at hconst
  change K*(N/D)^(-gamma) ≤ eta/2*(1-q)*(T/N)^gamma
  calc
    _ = K*(D^gamma/N^gamma) := by rw [hinv]
    _ ≤ ((1-q)/2*B^gamma)*(D^gamma/N^gamma) :=
      mul_le_mul_of_nonneg_right hconst (div_nonneg hDpow.le hNpow.le)
    _ = ((1-q)/2*(B^gamma*D^gamma))/N^gamma := by ring
    _ ≤ ((1-q)/2*(T^gamma*eta))/N^gamma :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmass (by linarith only [hq])) hNpow.le
    _ = _ := by rw [Real.div_rpow hT hN.le]; ring

#print axioms iteration_cutoff_error

/-- A real-valued support potential, zero at the stopping threshold. -/
def concreteIterationBudget (T eta gamma N : ℝ) : ℝ :=
  if N ≤ T then 0 else eta/2*(1-(27/32 : ℝ)^gamma*(T/N)^gamma)

theorem iteration_budget_bounds (T eta gamma N : ℝ)
    (hT : 0 ≤ T) (heta : 0 ≤ eta) (hg : 0 < gamma) :
    0 ≤ concreteIterationBudget T eta gamma N ∧
      concreteIterationBudget T eta gamma N ≤ eta/2 := by
  unfold concreteIterationBudget
  by_cases hN : N ≤ T
  · rw [if_pos hN]
    exact ⟨le_rfl,by linarith only [heta]⟩
  · rw [if_neg hN]
    have hN0 : 0 < N := hT.trans_lt (lt_of_not_ge hN)
    have hs := support_scale_le_one T N gamma hT hN0 (le_of_lt (lt_of_not_ge hN)) hg
    have hs0 := Real.rpow_nonneg (div_nonneg hT hN0.le) gamma
    have hq := support_power_ratio gamma hg
    have hprod0 := mul_nonneg hq.1.le hs0
    have hprod1 : (27/32 : ℝ)^gamma*(T/N)^gamma ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left hs hq.1.le).trans
        (by simpa only [mul_one] using hq.2.le)
    constructor
    · exact mul_nonneg (by linarith only [heta]) (sub_nonneg.mpr hprod1)
    · calc
        _ ≤ eta/2*1 := mul_le_mul_of_nonneg_left
          (by linarith only [hprod0]) (by linarith only [heta])
        _ = _ := mul_one _

#print axioms iteration_budget_bounds

/-- The actual contraction 27/32 pays for one reduction and the remaining
potential, whether the next support is terminal or not. -/
theorem iteration_budget_step (T eta gamma N N' e : ℝ)
    (hT : 0 ≤ T) (heta : 0 ≤ eta) (hg : 0 < gamma)
    (hN : T < N) (hshrink : N' ≤ (27/32 : ℝ)*N)
    (he : e ≤ eta/2*(1-(27/32 : ℝ)^gamma)*(T/N)^gamma) :
    e + concreteIterationBudget T eta gamma N' ≤
      concreteIterationBudget T eta gamma N := by
  have hN0 : 0 < N := hT.trans_lt hN
  have hA : 0 ≤ eta/2 := by linarith only [heta]
  unfold concreteIterationBudget
  rw [if_neg (not_le.mpr hN)]
  by_cases ht : N' ≤ T
  · rw [if_pos ht,add_zero]
    have hs := support_scale_le_one T N gamma hT hN0 hN.le hg
    have hm := mul_le_mul_of_nonneg_left hs hA
    nlinarith only [he,hm]
  · rw [if_neg ht]
    have hN' : 0 < N' := hT.trans_lt (lt_of_not_ge ht)
    have hs := reverse_support_scale T N N' gamma hT hN0 hN' hg hshrink
    have hm := mul_le_mul_of_nonneg_left hs hA
    nlinarith only [he,hm]

#print axioms iteration_budget_step

end
end PTIterationScale

