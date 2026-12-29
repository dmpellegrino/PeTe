import Moments
import Threshold
import Packing
namespace TypicalBH.Moments
open MeasureTheory Finset Real TypicalBH.Torus
open scoped ComplexConjugate
noncomputable section
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
variable {n m : ℕ} {Λ : Finset (Fin n → ℕ)}

lemma Qcont (Λ : Finset (Fin n → ℕ)) : Continuous (Q Λ) := by
  unfold Q
  fun_prop

theorem badMeasure (hd : ∀ a : ↥Λ, ∑ j, a.val j = m) (hm : 0 < m)
    (hN : Λ.Nonempty) {D : ℝ} (hD : D = (Λ.card:ℝ)^(1/(m:ℝ))) (h64 : 64 ≤ D) :
    (μ n).real {z | ((4:ℝ)^m)⁻¹ * Λ.card < ‖Q Λ z‖} ≤
      exp (-2 * ((m:ℝ)*log 4*D/256)) := by
  let k := ⌊D/64⌋₊
  have hk : (k:ℝ) ≤ D/64 := Nat.floor_le (by linarith)
  have hk1 : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hk2 : D/64 < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have hp : 0 < (Λ.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hN
  have hpow : D ^ m = (Λ.card:ℝ) := by
    rw [hD, ← Real.rpow_mul_natCast hp.le, one_div, inv_mul_cancel₀ (by positivity : (m:ℝ) ≠ 0),
      Real.rpow_one]
  refine momentArithmetic (k := k) hp hpow (by linarith) (by
    have hu : (1:ℝ) ≤ k := by exact_mod_cast hk1
    linarith) ?_
  let b := ((4:ℝ)^m)⁻¹ * Λ.card
  have hi := ((Qcont Λ).norm.pow (2*k)).integrable_of_hasCompactSupport
    (μ := μ n) (HasCompactSupport.of_compactSpace _)
  have ha := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun z => pow_nonneg (norm_nonneg (Q Λ z)) (2*k))) hi (b^(2*k))
  refine le_trans ?_ (ha.trans (uniformMoment hd k))
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun z hz =>
    pow_le_pow_left₀ (by unfold b; positivity : 0 ≤ b) (le_of_lt hz) _) (by positivity)

theorem lemma35 (hd : ∀ a : ↥Λ, ∑ j, a.val j = m) (hm : 0 < m)
    (hN : Λ.Nonempty) {D : ℝ} (hD : D = (Λ.card:ℝ)^(1/(m:ℝ))) (h64 : 64 ≤ D) :
    let L := (m:ℝ) * log 4 * D / 256
    ∃ z : Fin ⌈exp L⌉₊ → T n, ∀ i j, i ≠ j →
      ‖Q Λ (z i / z j)‖ ≤ ((4:ℝ)^m)⁻¹ * Λ.card := by
  intro L
  let B := {z : T n | ((4:ℝ)^m)⁻¹ * Λ.card < ‖Q Λ z‖}
  have hs : ∀ x, x ∉ B → x⁻¹ ∉ B := by
    intro x h
    have hi : Q Λ x⁻¹ = conj (Q Λ x) := by
      simp only [Q, Pi.inv_apply, Circle.coe_inv_eq_conj, map_sum, map_prod, map_pow]
    change ¬ _ < ‖Q Λ x⁻¹‖
    rw [hi, RCLike.norm_conj]
    exact h
  have hl : 0 ≤ L := by
    have : 0 < D := by linarith
    have : 0 ≤ log 4 := log_nonneg (by norm_num)
    unfold L
    positivity
  obtain ⟨z,hz⟩ := Packing.greedy (μ n) B hs hl (badMeasure hd hm hN hD h64)
  exact ⟨z, fun i j hij => le_of_not_gt (hz i j hij)⟩
#print axioms badMeasure
#print axioms lemma35
end
end TypicalBH.Moments

