import Mathlib

namespace PTIterationScale

/-- The support contraction 27/32 gives a strictly contracting
factor for every positive real exponent gamma. -/
theorem support_power_ratio (gamma : ℝ) (hg : 0 < gamma) :
    0 < (27/32 : ℝ)^gamma ∧ (27/32 : ℝ)^gamma < 1 :=
  ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one (by norm_num) (by norm_num) hg⟩

/-- The reverse scale required by the potential in Section 6.
The exponent is real, not restricted to integer powers. -/
theorem reverse_support_scale (K N N' gamma : ℝ)
    (hK : 0 ≤ K) (hN : 0 < N) (hN' : 0 < N')
    (hg : 0 < gamma) (hs : N' ≤ (27/32 : ℝ)*N) :
    (K/N)^gamma ≤ (27/32 : ℝ)^gamma*(K/N')^gamma := by
  have hratio : K/N ≤ (27/32 : ℝ)*(K/N') := by
    apply (div_le_iff₀ hN).2
    have h := mul_le_mul_of_nonneg_left hs (div_nonneg hK hN'.le)
    have he : (K/N')*N' = K := by field_simp [ne_of_gt hN']
    calc
      K = (K/N')*N' := he.symm
      _ ≤ (K/N')*((27/32 : ℝ)*N) := h
      _ = _ := by ring
  calc
    _ ≤ ((27/32 : ℝ)*(K/N'))^gamma :=
      Real.rpow_le_rpow (div_nonneg hK hN.le) hratio hg.le
    _ = _ := Real.mul_rpow (by norm_num) (div_nonneg hK hN'.le)

/-- The scale at each nonterminal state is bounded by one. -/
theorem support_scale_le_one (K N gamma : ℝ)
    (hK : 0 ≤ K) (hN : 0 < N) (hKN : K ≤ N) (hg : 0 < gamma) :
    (K/N)^gamma ≤ 1 := by
  have h : K/N ≤ 1 := (div_le_iff₀ hN).2 (by simpa using hKN)
  simpa only [Real.one_rpow] using
    Real.rpow_le_rpow (div_nonneg hK hN.le) h hg.le

#print axioms support_power_ratio
#print axioms reverse_support_scale
#print axioms support_scale_le_one

end PTIterationScale

