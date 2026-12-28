import FarmerJohnson.GeneralSummingProperties

/-! The extended-real norm is attained whenever finite, and is exactly
the supremum of its restrictions to finite metric subsets. -/

namespace FarmerJohnson.Summing
variable {α β ι : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] [Fintype ι]

theorem ordinaryDenominator_nonneg (u v : ι → α) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (p : ℝ) (hp : 0 < p) :
    0 ≤ ordinaryDenominator u v w p := by
  have hb := scalarValues_bddAbove u v w hw p hp.le (fun r => Real.rpow r (1/p))
    (fun _ _ ha hab => Real.rpow_le_rpow ha hab (by positivity))
  let g : α → ℝ := fun _ => 0
  have hm : Real.rpow (poweredScalarSum u v w p g) (1/p) ∈
      scalarValues u v w p (fun r => Real.rpow r (1/p)) :=
    ⟨⟨g,constant_scalar_lipschitz 0⟩,rfl⟩
  exact (Real.rpow_nonneg (poweredScalarSum_nonneg u v w hw p g) _).trans (le_csSup hb hm)

/-- A finite upper bound on the infimum of all admissible constants
is itself admissible. This uses the scalar supremum being nonnegative. -/
theorem piLExtended_le_iff_admissible (S : α → β) (p C : ℝ)
    (hp : 0 < p) (hC : 0 ≤ C) :
    piLExtended S p ≤ ENNReal.ofReal C ↔ Admissible S p C := by
  constructor
  · intro hn k u v w hw
    let D := ordinaryDenominator u v w p
    let N := Real.rpow (poweredNumerator S u v w p) (1/p)
    change N ≤ C*D
    have hD : 0 ≤ D := ordinaryDenominator_nonneg u v w hw p hp
    by_contra! hbad
    by_cases hD0 : D = 0
    · have hnot : ¬ IsLipschitzPSumming S p := by
        rintro ⟨c, _, hc⟩
        have H := hc k u v w hw
        change N ≤ c*D at H
        rw [hD0,mul_zero] at H hbad
        exact (not_lt_of_ge H) hbad
      rw [piLExtended_eq_top_of_not_summing S p hnot] at hn
      exact ENNReal.ofReal_ne_top (top_unique hn)
    · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
      have hR : C < N/D := (lt_div_iff₀ hDpos).mpr hbad
      have hbound : ENNReal.ofReal (N/D) ≤ piLExtended S p := by
        apply le_sInf
        rintro _ ⟨c,rfl⟩
        have H := c.property.2 k u v w hw
        change N ≤ c.val*D at H
        exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hDpos).mpr H)
      exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff hC).mp (hbound.trans hn))) hR
  · exact piLExtended_le_of_admissible S p C hC

theorem piLExtended_restrict (S : α → β) (p : ℝ) (s : Set α) :
    piLExtended (fun x : s => S x.val) p ≤ piLExtended S p := by
  apply le_sInf
  rintro _ ⟨C,rfl⟩
  exact piLExtended_le_of_admissible _ p C.val C.property.1
    (testAdmissible_restrict S p C.val _ C.property.2 s)

/-- The exact finite-subset testing identity, including the value ∞. -/
theorem piLExtended_eq_iSup_finite_subsets (S : α → β) (p : ℝ) (hp : 0 < p) :
    piLExtended S p =
      ⨆ s : {s : Set α // s.Finite}, piLExtended (fun x : s.val => S x.val) p := by
  let K := ⨆ s : {s : Set α // s.Finite}, piLExtended (fun x : s.val => S x.val) p
  change piLExtended S p = K
  apply le_antisymm
  · by_cases hk : K = ⊤
    · rw [hk]; exact le_top
    · have hK : K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hk).symm
      rw [hK]
      apply piLExtended_le_of_admissible S p K.toReal ENNReal.toReal_nonneg
      apply (admissible_iff_finite_subsets S p K.toReal).mpr
      intro s hs
      apply (piLExtended_le_iff_admissible (fun x : s => S x.val)
        p K.toReal hp ENNReal.toReal_nonneg).mp
      rw [← hK]
      exact le_iSup (fun t : {s : Set α // s.Finite} =>
        piLExtended (fun x : t.val => S x.val) p) ⟨s,hs⟩
  · apply iSup_le
    intro s
    exact piLExtended_restrict S p s.val

end FarmerJohnson.Summing

#print axioms FarmerJohnson.Summing.ordinaryDenominator_nonneg
#print axioms FarmerJohnson.Summing.piLExtended_le_iff_admissible
#print axioms FarmerJohnson.Summing.piLExtended_restrict
#print axioms FarmerJohnson.Summing.piLExtended_eq_iSup_finite_subsets
