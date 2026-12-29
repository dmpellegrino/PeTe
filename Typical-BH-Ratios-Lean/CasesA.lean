import TheoremB
namespace TypicalBH
open MeasureTheory Real Torus Radial
variable {n m : ℕ} (Λ : Finset (Fin n → ℕ)) [Nonempty ↥Λ]

theorem casesA (hm : 2 ≤ m) (hd : ∀ a : ↥Λ, ∑ i, a.val i = m)
    (h3 : 3 ≤ Λ.card → (Λ.card : ℝ) ^ (1/(m:ℝ)) ≤ 2 →
      let x := 2 * (Λ.card : ℝ) * ((Λ.card : ℝ) ^ (1/(m:ℝ)) - 1)
      ∃ q : ℝ, sphereTail Λ m 1 ≤ 2 * exp (-(exp (-12)/3 * (Λ.card : ℝ))) * q ∧ q ≤ 1 ∧
        (0 < x → x ≤ 1 → q ≤ 2 * x^2 * log (exp 1 / x)))
    : sphereTail Λ m 1 ≤ constantA 600 * log m / (m:ℝ)^2 := by
  have hp : 0 < m := by omega
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [show constantA 600 = constantA ((600:ℕ):ℝ) by norm_num]
  have hu : sphereTail Λ m 1 ≤ 1 := by
    unfold sphereTail Measure.real
    rw [← lemma33b hp]
    exact measureReal_le_one
  refine theoremANumerical (N := Λ.card) (m₀ := 600) hm' hu ?_ h3 ?_ ?_
  · intro h
    have hz : {a : S (Coeff Λ) | 1 < sphereRatio m a} = ∅ :=
      Set.eq_empty_of_forall_notMem fun a => not_lt.mpr (ratioAtMostTwo hp h (coeffs a.val))
    unfold sphereTail
    rw [hz, measureReal_empty]
  · intro h _
    have h1 : (1:ℝ) ≤ m := by linarith
    have hn : (1:ℝ) ≤ Λ.card := by rw [← Fintype.card_coe]; exact_mod_cast Fintype.card_pos
    have hb := Real.rpow_le_self_of_one_le hn ((div_le_one (by positivity)).mpr h1)
    have hn2 : 2 < Λ.card := by exact_mod_cast (h.trans_le hb)
    simpa using moderateTail Λ hp (by omega) (show (0:ℝ) < 1 by norm_num)
  · intro h₀ hD
    have ht : 600 ≤ m := by exact_mod_cast h₀
    have h6 : (600:ℝ) ≤ m := by exact_mod_cast ht
    have h4 : 0 < log 4 := by linarith [largeLogFour]
    have hs : 10240000 / (16129*(1:ℝ)^2*log 4) ≤ (m:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul h6 largeLogFour (by norm_num) (by positivity)]
    have hm4 : 460 ≤ m := by omega
    let D := (Λ.card:ℝ)^(1/(m:ℝ))
    obtain ⟨hl,hδ,_⟩ := largeLevel hm4 hD one_pos hs (L := (m:ℝ)*log 4*D/256) rfl
    unfold sphereTail Measure.real
    rw [← lemma33b hp, Real.rpow_natCast, mul_div_right_comm D]
    exact largeReduction hm4 one_pos hs hd hD (gridEstimate _ hl hδ)
#print axioms casesA
end TypicalBH

