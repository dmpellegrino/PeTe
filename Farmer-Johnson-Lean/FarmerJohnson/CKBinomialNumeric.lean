import FarmerJohnson.CKProfileEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Compare a very short binomial sum with a much more distant
binomial coefficient, using a power estimate at index 128d. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section

theorem choose_le_choose_to_half (n i j : ℕ) (hij : i≤j) (hj : j≤n/2) :
    n.choose i ≤ n.choose j := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    simp [hi]
  | succ j ih =>
    by_cases h : i=j+1
    · simp [h]
    · exact (ih (by omega) (by omega)).trans
        (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_le_choose_between (n r k : ℕ) (hrk : r≤k) (hrn : r≤n-k) (hkn : k≤n) :
    n.choose r ≤ n.choose k := by
  by_cases hk : k≤n/2
  · exact choose_le_choose_to_half n r k hrk hk
  · rw [← Nat.choose_symm hkn]
    exact choose_le_choose_to_half n r (n-k) hrn (by omega)

theorem shortChooseSum_pow32_le_choose_of_power_bounds
    (n d k : ℕ) (hk : 0<k) (hrel : 200000*d≤k) (hratio : 5*k≤3*n)
    (hupper : 0<d → shortChooseSum n d ≤ (4*(n:ℝ)/(2*(d:ℝ)))^(2*d))
    (hlower : 0<d → ((n:ℝ)/(128*(d:ℝ)))^(128*d) ≤ (n.choose (128*d):ℝ)) :
    shortChooseSum n d ^ 32 ≤ (n.choose k:ℝ) := by
  have hkn : k≤n := by omega
  by_cases hdz : d=0
  · subst d
    simp [shortChooseSum]
    exact_mod_cast Nat.choose_pos hkn
  have hd : 0<d := Nat.pos_of_ne_zero hdz
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hnR : (200000:ℝ)*d≤n := by exact_mod_cast hrel.trans hkn
  let x : ℝ := (n:ℝ)/(128*(d:ℝ))
  have hx : 256≤x := by
    dsimp [x]
    apply (le_div_iff₀ (by positivity : 0<128*(d:ℝ))).mpr
    linarith
  have hx0 : 0≤x := by linarith
  have hcmp : 4*(n:ℝ)/(2*(d:ℝ))≤x^2 := by
    have he : 4*(n:ℝ)/(2*(d:ℝ))=256*x := by
      dsimp [x]
      field_simp
      ring
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx0]
  have hchoose : (n.choose (128*d):ℝ)≤ n.choose k := by
    exact_mod_cast choose_le_choose_between n (128*d) k (by omega) (by omega) hkn
  calc
    _ ≤ ((4*(n:ℝ)/(2*(d:ℝ)))^(2*d))^32 :=
      pow_le_pow_left₀ (shortChooseSum_nonneg n d) (hupper hd) _
    _ = (4*(n:ℝ)/(2*(d:ℝ)))^(64*d) := by rw [← pow_mul]; congr 1; omega
    _ ≤ (x^2)^(64*d) := pow_le_pow_left₀ (by positivity) hcmp _
    _ = x^(128*d) := by rw [← pow_mul]; congr 1; omega
    _ ≤ (n.choose (128*d):ℝ) := hlower hd
    _ ≤ _ := hchoose

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.choose_le_choose_to_half
#print axioms FarmerJohnson.CK.choose_le_choose_between
#print axioms FarmerJohnson.CK.shortChooseSum_pow32_le_choose_of_power_bounds
