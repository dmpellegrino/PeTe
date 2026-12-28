import FarmerJohnson.CKBinomialNumeric
import FarmerJohnson.CKChooseAnalytic

/-! Explicit numerical binomial domination for the K₄ expansion union
bound, with all constants verified. -/
namespace FarmerJohnson.CK
noncomputable section

theorem shortChooseSum_pow32_le_choose
    (n d k : ℕ) (hk : 0<k) (hrel : 200000*d≤k) (hratio : 5*k≤3*n) :
    shortChooseSum n d ^ 32 ≤ (n.choose k:ℝ) := by
  apply shortChooseSum_pow32_le_choose_of_power_bounds n d k hk hrel hratio
  · intro hd
    exact shortChooseSum_le_pow_four n d hd (by omega)
  · intro _
    have h := choose_ge_div_pow n (128*d) (by omega)
    push_cast at h
    exact h

theorem shortChooseSum_pow_le_choose
    (n d k p : ℕ) (hk : 0<k) (hrel : 200000*d≤k) (hratio : 5*k≤3*n) (hp : p≤32) :
    shortChooseSum n d ^ p ≤ (n.choose k:ℝ) := by
  have h1 : 1≤shortChooseSum n d := by
    simpa using choose_le_shortChooseSum n d 0 (by omega)
  exact (pow_le_pow_right₀ h1 hp).trans (shortChooseSum_pow32_le_choose n d k hk hrel hratio)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.shortChooseSum_pow32_le_choose
#print axioms FarmerJohnson.CK.shortChooseSum_pow_le_choose
