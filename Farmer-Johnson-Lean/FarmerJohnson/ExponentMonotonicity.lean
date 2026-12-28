import FarmerJohnson.ZZZZZWeightedCubeMetricBridge
import Mathlib.Analysis.MeanInequalities

/-! Lipschitz p-summing inclusion for p≤q, using the manuscript's finite
weighted Hölder argument. All scalar suprema are the actual metric
test suprema. -/
noncomputable section
open scoped BigOperators ENNReal
namespace FarmerJohnson.Summing

variable {J : Type*} [Fintype J]

/-- Weighted Hölder in the form needed to pass from p to q. -/
theorem weighted_holder_for_inclusion (a u v : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (p q : ℝ) (hp : 0<p) (hpq : p<q) :
    (∑ j, a j*(u j)^(q-p)*(v j)^p) ≤
      (∑ j, a j*(u j)^q)^((q-p)/q) * (∑ j, a j*(v j)^q)^(p/q) := by
  have hq : 0<q := hp.trans hpq
  let r := (q-p)/q
  let s := p/q
  have hr : 0<r := div_pos (sub_pos.mpr hpq) hq
  have hs : 0<s := div_pos hp hq
  have hsum : r+s=1 := by dsimp [r,s]; field_simp
  have hconj : (1/r).HolderConjugate (1/s) := by
    apply Real.holderConjugate_iff.mpr
    constructor
    · apply (lt_div_iff₀ hr).mpr
      linarith
    · simp only [one_div,inv_inv]
      exact hsum
  let f : J → ℝ := fun j => (a j*(u j)^q)^r
  let g : J → ℝ := fun j => (a j*(v j)^q)^s
  have hf (j : J) : 0≤f j := Real.rpow_nonneg (mul_nonneg (ha j) (Real.rpow_nonneg (hu j) _)) _
  have hg (j : J) : 0≤g j := Real.rpow_nonneg (mul_nonneg (ha j) (Real.rpow_nonneg (hv j) _)) _
  have hfr (j : J) : |f j|^(1/r)=a j*(u j)^q := by
    rw [abs_of_nonneg (hf j)]
    unfold f
    rw [← Real.rpow_mul (mul_nonneg (ha j) (Real.rpow_nonneg (hu j) _)),
      mul_one_div_cancel hr.ne',Real.rpow_one]
  have hgs (j : J) : |g j|^(1/s)=a j*(v j)^q := by
    rw [abs_of_nonneg (hg j)]
    unfold g
    rw [← Real.rpow_mul (mul_nonneg (ha j) (Real.rpow_nonneg (hv j) _)),
      mul_one_div_cancel hs.ne',Real.rpow_one]
  have hqr : q*r=q-p := by dsimp [r]; field_simp
  have hqs : q*s=p := by dsimp [s]; field_simp
  have hfg (j : J) : f j*g j=a j*(u j)^(q-p)*(v j)^p := by
    unfold f g
    rw [Real.mul_rpow (ha j) (Real.rpow_nonneg (hu j) _),
      Real.mul_rpow (ha j) (Real.rpow_nonneg (hv j) _),
      ← Real.rpow_mul (hu j),← Real.rpow_mul (hv j),hqr,hqs]
    calc
      _ = ((a j)^r*(a j)^s)*((u j)^(q-p)*(v j)^p) := by ring
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg (ha j) hr.le hs.le,hsum,Real.rpow_one]
        ring
  have H := Real.inner_le_Lp_mul_Lq Finset.univ f g hconj
  simp only [hfg,hfr,hgs,one_div_div,div_one] at H
  exact H

variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

/-- Every p-summing Lipschitz map is q-summing with the same bound,
for all real 0<p≤q. -/
theorem admissible_exponent_mono (S : α → β) (p q C : ℝ)
    (hp : 0<p) (hpq : p≤q) (hC : 0≤C) (hS : Admissible S p C) :
    Admissible S q C := by
  by_cases hEq : p=q
  · subst q; exact hS
  have hpq' : p<q := lt_of_le_of_ne hpq hEq
  have hq : 0<q := hp.trans hpq'
  intro k x y a ha
  let u : Fin k → ℝ := fun j => dist (S (x j)) (S (y j))
  let b : Fin k → ℝ := fun j => a j*(u j)^(q-p)
  let N := poweredNumerator S x y a q
  let D := ordinaryDenominator x y a q
  let r := (q-p)/q
  let s := p/q
  have hr : 0<r := div_pos (sub_pos.mpr hpq') hq
  have hs : 0<s := div_pos hp hq
  have hsum : r+s=1 := by dsimp [r,s]; field_simp
  have hqs : q*s=p := by dsimp [s]; field_simp
  have hN : 0≤N := Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (Real.rpow_nonneg dist_nonneg _)
  have hD : 0≤D := ordinaryDenominator_nonneg x y a ha q hq
  change N^(1/q) ≤ C*D
  by_cases hNzero : N=0
  · rw [hNzero,Real.zero_rpow (by positivity : 1/q ≠ 0)]
    exact mul_nonneg hC hD
  have hNpos : 0<N := lt_of_le_of_ne hN (Ne.symm hNzero)
  have hb (j : Fin k) : 0≤b j := mul_nonneg (ha j) (Real.rpow_nonneg dist_nonneg _)
  have hpnum : poweredNumerator S x y b p = N := by
    unfold poweredNumerator N b u
    apply Finset.sum_congr rfl
    intro j hj
    change a j*(u j)^(q-p)*(u j)^p=a j*(u j)^q
    rw [mul_assoc,← Real.rpow_add_of_nonneg (by exact dist_nonneg) (sub_nonneg.mpr hpq) hp.le,
      sub_add_cancel]
  have hden : poweredDenominator x y b p ≤ N^r*(D^q)^s := by
    unfold poweredDenominator
    apply csSup_le (scalarValues_nonempty _ _ _ _ _)
    rintro _ ⟨g,rfl⟩
    let v : Fin k → ℝ := fun j => |g.val (x j)-g.val (y j)|
    have hHolder := weighted_holder_for_inclusion a u v ha (fun _ => dist_nonneg)
      (fun _ => abs_nonneg _) p q hp hpq'
    have hG : poweredScalarSum x y a q g.val ≤ poweredDenominator x y a q :=
      le_csSup (scalarValues_bddAbove _ _ _ ha q hq.le id (fun _ _ _ h => h)) ⟨g,rfl⟩
    rw [← ordinaryDenominator_rpow_eq_powered x y a ha q hq] at hG
    change (∑ j, a j*(u j)^(q-p)*(v j)^p) ≤ _
    exact hHolder.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (poweredScalarSum_nonneg x y a ha q g.val) hG hs.le)
      (Real.rpow_nonneg hN _))
  have hpow := (admissible_iff_powered_rpow S p C hp hC).mp hS k x y b hb
  change poweredNumerator S x y b p ≤ C^p*poweredDenominator x y b p at hpow
  rw [hpnum] at hpow
  have hmain : N ≤ C^p*(N^r*(D^q)^s) :=
    hpow.trans (mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hC _))
  rw [← Real.rpow_mul hD,hqs] at hmain
  have hnFact : N=N^r*N^s := by
    rw [← Real.rpow_add_of_nonneg hN hr.le hs.le,hsum,Real.rpow_one]
  have hcancel : N^s ≤ C^p*D^p := by
    apply (mul_le_mul_left (Real.rpow_pos_of_pos hNpos r)).mp
    rw [← hnFact]
    calc
      N ≤ C^p*(N^r*D^p) := hmain
      _ = N^r*(C^p*D^p) := by ring
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hN _) (mul_nonneg hC hD) hp).mp
  rw [← Real.rpow_mul hN,Real.mul_rpow hC hD,show (1/q)*p=s by dsimp [s]; ring]
  exact hcancel

/-- The extended constants are monotone, also when the original
constant is infinite. -/
theorem piLExtended_exponent_mono (S : α → β) (p q : ℝ) (hp : 0<p) (hpq : p≤q) :
    piLExtended S q ≤ piLExtended S p := by
  apply le_sInf
  rintro _ ⟨C,rfl⟩
  exact piLExtended_le_of_admissible S q C.val C.property.1
    (admissible_exponent_mono S p q C.val hp hpq C.property.1 C.property.2)

end FarmerJohnson.Summing
end

#print axioms FarmerJohnson.Summing.weighted_holder_for_inclusion
#print axioms FarmerJohnson.Summing.admissible_exponent_mono
#print axioms FarmerJohnson.Summing.piLExtended_exponent_mono
