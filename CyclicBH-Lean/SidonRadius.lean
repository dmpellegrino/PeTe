import HomogeneousBohr
import LayerCounting

namespace CyclicBH
open Finset

theorem homogeneousFrequencyLayer_card (q n d : ℕ) [NeZero q] :
    (homogeneousFrequencyLayer q n d).card = n.choose d * (q-1)^d := by
  let e : (homogeneousFrequencyLayer q n d) ≃
      {p : Fin n → ZMod q // (supp p).card = d} :=
    { toFun := fun p => ⟨p.val, (mem_filter.mp p.property).2⟩
      invFun := fun p => ⟨p.val, mem_filter.mpr ⟨mem_univ _, p.property⟩⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, cyclicLayerCardinality]

theorem homogeneousBohrLower_binomial (q n d : ℕ) [NeZero q]
    (hq : 2 ≤ q) (hd : 0 < d) (hdn : d ≤ n) :
    (optimalUniformBH q d) ^ (-(d : ℝ)⁻¹) *
      (n.choose d : ℝ) ^ (-((d : ℝ)-1)/(2*(d : ℝ)^2)) *
      ((q : ℝ)-1) ^ (-((d : ℝ)-1)/(2*(d : ℝ))) ≤ homogeneousBohrRadius q n d := by
  have hc : 0 < (homogeneousFrequencyLayer q n d).card := by
    rw [homogeneousFrequencyLayer_card]
    exact Nat.mul_pos (Nat.choose_pos hdn) (pow_pos (by omega) _)
  have H := homogeneousBohrLower q n d hd hc
  rw [homogeneousFrequencyLayer_card, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at H
  rw [Real.mul_rpow (by positivity) (by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      exact pow_nonneg (by linarith : 0 ≤ (q : ℝ)-1) _), ← Real.rpow_natCast_mul (by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      linarith : 0 ≤ (q : ℝ)-1)] at H
  have he : (d : ℝ) * (-((d : ℝ)-1)/(2*(d : ℝ)^2)) =
      -((d : ℝ)-1)/(2*(d : ℝ)) := by
    have hd' : 0 < (d : ℝ) := by positivity
    field_simp
  rw [he, ← mul_assoc] at H
  exact H

end CyclicBH
#print axioms CyclicBH.homogeneousFrequencyLayer_card
#print axioms CyclicBH.homogeneousBohrLower_binomial
