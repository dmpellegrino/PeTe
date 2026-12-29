import UpperC
import TailScale
import MeanScale
import TailMean
import TailIntegrable
import RadialLaw
namespace TypicalBH
open Real MeasureTheory Radial Torus Filter
noncomputable section

lemma integrableSupC {n : ℕ} (Λ : Finset (Fin n → ℕ)) :
    Integrable (fun a : Coeff Λ => supDisc Λ (coeffs a)) (gaussian (Coeff Λ)) := by
  have hi : Integrable (fun a : Coeff Λ => a) (gaussian (Coeff Λ)) := gaussianId.integrable
  refine (hi.norm.const_mul (√(Λ.card:ℝ))).mono'
    ((measurableSup Λ).comp measurable_coeffs).aestronglyMeasurable ?_
  filter_upwards with a
  have h := supDiscBound (coeffs a)
  rw [coeff_energy, sqrt_sq (norm_nonneg _)] at h
  rw [Real.norm_of_nonneg ((sqrt_nonneg _).trans (parsevalDisc Λ (coeffs a)).2)]
  exact h

theorem lemma62tail {x ε : ℝ} (hx : 1 < x) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      (gaussian (Coeff (full m n))).real
        {a | x * √(((full m n).card:ℝ)*height m n) < supDisc (full m n) (coeffs a)} ≤
      exp (-(x^2-1-ε)*height m n) := by
  obtain ⟨δ,hδ,hs⟩ := tailScale hx he
  filter_upwards [hs,upperChainC hδ,eventually_ge_atTop 3] with m hb hu hm
  intro n hn
  have : NeZero n := ⟨by omega⟩
  have hp : 0 < ((full m n).card:ℝ) := by rw [← Fintype.card_coe]; positivity
  have hl : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  have hx0 : 0 < x := by linarith
  obtain ⟨h1,h2⟩ := hb n hn
  have h := hu n hn _ (by positivity) h1
  rw [mul_div_cancel₀ _ (by positivity)] at h
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h.trans h2)
  intro a ha
  apply (lt_div_iff₀ (sqrt_pos.mpr hp)).mpr
  rw [mul_assoc, mul_comm (√(height m n)), ← sqrt_mul hp.le]
  exact ha

theorem lemma62mean {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      (∫ a, supDisc (full m n) (coeffs a) ∂gaussian (Coeff (full m n))) ≤
        (1+ε)*√(((full m n).card:ℝ)*height m n) := by
  obtain ⟨δ,hδ,hs⟩ := meanScale he
  filter_upwards [hs,upperChainC hδ,asymGrid hδ,eventually_ge_atTop 3] with m hb hu hg hm
  intro n hn
  have : NeZero n := ⟨by omega⟩
  have hp : 0 < ((full m n).card:ℝ) := by rw [← Fintype.card_coe]; positivity
  have hl : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  let J := (1+δ)*height m n
  let c := 1+32/log m
  have hc : 0 < c := by unfold c; positivity
  have hH : 1 ≤ height m n := le_trans (by exact_mod_cast (show 1 ≤ n by omega)) (hg n hn).2
  have hj : 1 ≤ J := by unfold J; nlinarith
  have hj' : 1 ≤ √J := by exact Real.one_le_sqrt.mpr hj
  have ht : (∫ a, maxC a ∂gaussian (Coeff (full m n))) ≤ c*√J+3*c := by
    apply tailMean _ (((measurableSup _).comp measurable_coeffs).div_const _)
      (fun a => div_nonneg ((sqrt_nonneg _).trans (parsevalDisc _ _).2) (sqrt_nonneg _))
      (by positivity) hc
    intro t ht
    have h1 : J ≤ (√J+t)^2 := by nlinarith [sq_sqrt (by linarith : 0 ≤ J)]
    rw [← mul_add]
    refine (hu n hn _ (by positivity) h1).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    change J - (√J+t)^2 ≤ -t
    nlinarith [sq_sqrt (by linarith : 0 ≤ J)]
  unfold maxC at ht
  rw [integral_div] at ht
  have hk := ht.trans ((show c*√J+3*c = c*(√J+3) by ring).le.trans (hb n hn))
  rw [div_le_iff₀ (sqrt_pos.mpr hp)] at hk
  rw [sqrt_mul hp.le]
  exact hk.trans_eq (by ring)
#print axioms integrableSupC
#print axioms lemma62mean
#print axioms lemma62tail
end
end TypicalBH

