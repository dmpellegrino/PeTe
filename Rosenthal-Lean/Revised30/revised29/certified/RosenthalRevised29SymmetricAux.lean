import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Auxiliary calculations for the symmetric-basis corollary of Revised29.
No classification theorem or Dvoretzky theorem is assumed here.
-/
namespace RosenthalRevised29SymmetricAux
noncomputable section

/-- Exact conversion from the sum-of-p-powers model to the maximum model. -/
theorem sumPower_compare_max {p A B : ℝ} (hp : 0 < p)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    max A B ≤ (A^p + B^p)^(1/p) ∧
      (A^p + B^p)^(1/p) ≤ (2:ℝ)^(1/p)*max A B := by
  have hM : 0 ≤ max A B := hA.trans (le_max_left _ _)
  have hAp := Real.rpow_nonneg hA p
  have hBp := Real.rpow_nonneg hB p
  have hsum : 0 ≤ A^p+B^p := add_nonneg hAp hBp
  have hp' : 0 ≤ 1/p := one_div_nonneg.mpr hp.le
  have hpr : p*(1/p)=1 := by field_simp
  constructor
  · apply max_le
    · have h := Real.rpow_le_rpow hAp (le_add_of_nonneg_right hBp) hp'
      rwa [← Real.rpow_mul hA, hpr, Real.rpow_one] at h
    · have h := Real.rpow_le_rpow hBp (le_add_of_nonneg_left hAp) hp'
      rwa [← Real.rpow_mul hB, hpr, Real.rpow_one] at h
  · have hAp' := Real.rpow_le_rpow hA (le_max_left A B) hp.le
    have hBp' := Real.rpow_le_rpow hB (le_max_right A B) hp.le
    have h : A^p+B^p ≤ 2*(max A B)^p := by linarith
    have h' := Real.rpow_le_rpow hsum h hp'
    rwa [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg hM p),
      ← Real.rpow_mul hM, hpr, Real.rpow_one] at h'

/-- Clipping the model weight to the allowed [t,1] interval only changes
an overall scalar, assuming the usual finite-dimensional norm comparison. -/
theorem clippedWeight_eq {A B t ω : ℝ}
    (hB : 0 ≤ B) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hω : 0 ≤ ω)
    (hBA : t*B ≤ A) (hAB : A ≤ B) :
    let w := max t (min 1 ω)
    let c := max 1 ω
    t ≤ w ∧ w ≤ 1 ∧ 0 < c ∧ max A (ω*B) = c*max A (w*B) := by
  dsimp only
  refine ⟨le_max_left _ _, max_le ht1 (min_le_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  by_cases hω1 : ω ≤ 1
  · rw [max_eq_left hω1, min_eq_right hω1, one_mul]
    by_cases hωt : ω ≤ t
    · rw [max_eq_left hωt, max_eq_left hBA,
        max_eq_left ((mul_le_mul_of_nonneg_right hωt hB).trans hBA)]
    · rw [max_eq_right (le_of_not_ge hωt)]
  · have h1ω := le_of_not_ge hω1
    rw [max_eq_right h1ω, min_eq_left h1ω, max_eq_right ht1, one_mul,
      max_eq_right hAB]
    rw [max_eq_right (hAB.trans (by simpa using mul_le_mul_of_nonneg_right h1ω hB))]

#print axioms sumPower_compare_max
#print axioms clippedWeight_eq


def sectionCost (p : ℝ) (n s D : ℝ) : ℝ :=
  n+min (n^(p/2)/D^p) (s^p/(n*D^(2*p)))

theorem sectionCost_compare {p n s t D B : ℝ}
    (hp : 0 < p) (hn : 0 ≤ n) (hs : 0 ≤ s) (ht : 0 ≤ t) (hD : 0 ≤ D)
    (hB : 1 ≤ B) (hst : s ≤ B*t) :
    sectionCost p n s D ≤ B^p*sectionCost p n t D := by
  let A := n^(p/2)/D^p
  let C := n*D^(2*p)
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg hn _) (Real.rpow_nonneg hD _)
  have hC : 0 ≤ C := mul_nonneg hn (Real.rpow_nonneg hD _)
  have hBp : 1 ≤ B^p := Real.one_le_rpow hB hp.le
  have hBp0 : 0 ≤ B^p := by linarith
  have hst' := Real.rpow_le_rpow hs hst hp.le
  rw [Real.mul_rpow (by linarith : 0 ≤ B) ht] at hst'
  have htail : s^p/C ≤ B^p*(t^p/C) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hst' hC
  change n+min A (s^p/C) ≤ B^p*(n+min A (t^p/C))
  rw [mul_add]
  have hm : min A (s^p/C) ≤ B^p*min A (t^p/C) := by
    rcases le_total A (t^p/C) with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_mul_of_one_le_left hA hBp)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans htail
  nlinarith [mul_le_mul_of_nonneg_right hBp hn]


/-- Exact scalar lower-bound transfer for Corollary 8.2. The inputs
are the upper model-section estimate, the symmetric-model cost comparison,
the distortion scaling, and Theorem A's lower estimate. No FLM reduction
of prescribed distortion is used. -/
theorem symmetric_lower_transfer {p n k s D L H b0 F0 F1 N : ℝ}
    (hp : 2 < p) (hn : 0 ≤ n) (hk : 0 ≤ k) (hs : 0 ≤ s)
    (hD : 0 ≤ D) (hL : 1 ≤ L) (hb0 : 0 < b0)
    (hsection : k ≤ H*s)
    (hmodelCost : sectionCost p n s D ≤ (2:ℝ)^(p-1)*F0)
    (hscale : F0 ≤ L^(2*p)*F1)
    (hlower : b0*F1 ≤ N) :
    (b0/((max 1 H)^p*(2:ℝ)^(p-1)*L^(2*p)))*sectionCost p n k D ≤ N := by
  have hr : 0 < p := by linarith
  have hL0 : 0 < L := by linarith
  let C := (max 1 H)^p*(2:ℝ)^(p-1)
  let Z := L^(2*p)
  let b := b0/(C*Z)
  have hC : 0 < C := mul_pos
    (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hZ : 0 < Z := Real.rpow_pos_of_pos hL0 _
  have hb : 0 < b := div_pos hb0 (mul_pos hC hZ)
  have hB : k ≤ max 1 H*s := hsection.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)
  have hcst : sectionCost p n k D ≤ C*F0 :=
    (sectionCost_compare hr hn hk hs hD (le_max_left _ _) hB).trans
      ((mul_le_mul_of_nonneg_left hmodelCost (Real.rpow_nonneg (by positivity) _)).trans_eq
      (by dsimp [C]; ring))
  have hh := mul_le_mul_of_nonneg_left
    (hcst.trans (mul_le_mul_of_nonneg_left hscale hC.le)) hb.le
  have he : b*(C*(Z*F1)) = b0*F1 := by
    dsimp [b]
    field_simp [hC.ne',hZ.ne'] <;> ring
  exact (hh.trans_eq he).trans hlower

#print axioms sectionCost_compare
#print axioms symmetric_lower_transfer

end
end RosenthalRevised29SymmetricAux
