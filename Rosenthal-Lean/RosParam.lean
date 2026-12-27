import RosBridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
open Real Finset RosExist
namespace RosParam
noncomputable def coef (q d r : ℝ) := 12*(2+1/(q-1))/r*(1+d/r^q)

lemma label_log {q d m a r h : ℝ} (hq : 1 < q) (hd : 0 < d)
    (ha : 0 < a) (ham : a ≤ m) (hr : exp 2 ≤ r) (hrq : 4*(q+2) ≤ r)
    (hh : coef q d r * a ≤ h) :
    2 ≤ log (m*r/a) ∧ 4*log (exp 1*(d*m)/h) ≤ r*log (m*r/a) := by
  have hr0 := (exp_pos 2).trans_le hr
  have hm := ha.trans_le ham
  have hq0 : 0 < q := by linarith
  have ht : r ≤ m*r/a := (le_div_iff₀ ha).mpr (by nlinarith)
  have ht0 := hr0.trans_le ht
  have ht2 := (Real.le_log_iff_exp_le ht0).mpr (hr.trans ht)
  have hx : 1 ≤ 12*(2+1/(q-1)) := by
    have hu := one_div_pos.mpr (sub_pos.mpr hq)
    linarith
  have hlo : a*d/(r*r^q) ≤ h := by
    apply le_trans _ hh
    unfold coef
    calc
      _ = 1/r*(d/r^q)*a := by ring
      _ ≤ _ := by gcongr; linarith
  have hp : 0 < h := lt_of_lt_of_le (by positivity) hlo
  have hu : exp 1*(d*m)/h ≤ exp 1*(m*r/a)*r^q := by
    rw [div_le_iff₀ hp]
    calc
      _ = exp 1*(m*r/a)*r^q*(a*d/(r*r^q)) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hl := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) ht0.ne',
    Real.log_exp, Real.log_rpow hr0] at hl
  have hlg := mul_le_mul_of_nonneg_left (Real.log_le_log hr0 ht) hq0.le
  exact ⟨ht2, by nlinarith [mul_le_mul_of_nonneg_right hrq (show 0 ≤ log (m*r/a) by linarith)]⟩

theorem small {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (σ : I → Equiv.Perm (J × K)) (A : Finset (J × K)) {r : ℕ} (hr : 0 < r) :
    (rich σ A r).card ≤ Fintype.card I * A.card := by
  let f := fun u : I × (J × K) => (u.1, ((σ u.1).symm u.2).1)
  have hs : rich σ A r ⊆ (univ ×ˢ A).image f := by
    rintro ⟨i,j⟩ hij
    obtain ⟨k,hk⟩ := card_pos.mp (hr.trans_le (mem_filter.mp hij).2)
    exact mem_image.mpr ⟨(i,σ i (j,k)), mem_product.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩, by simp [f]⟩
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_product,card_univ]))

theorem budget {m b : ℕ} (hm : 0 < m) (hb : 0 < b) (R : Finset ℕ) (hR : R.card ≤ b) :
    (m : ℝ) * R.card * (1/(exp 1 * ((m*b:ℕ):ℝ))^2) < 1 := by
  have hn : 1 ≤ ((m*b:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hm hb
  have he : ((m*b:ℕ):ℝ) < exp 1 * ((m*b:ℕ):ℝ) :=
    lt_mul_of_one_lt_left (by positivity) (Real.one_lt_exp_iff.mpr zero_lt_one)
  rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity), one_mul]
  have ht : (m:ℝ) * R.card ≤ ((m*b:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul_left m hR
  nlinarith
end RosParam
