import FarmerJohnson.CKSwitchingCounting

open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
variable {Ω : Type*} [Fintype Ω]

theorem finiteEventMass_badZero (bad : Ω→ℕ) :
    finiteEventMass (fun x => bad x=0) = ((badLevel bad 0).card:ℝ)/Fintype.card Ω := by
  unfold finiteEventMass badLevel
  congr

theorem switching_zero_mass [Nonempty Ω] (bad : Ω→ℕ) (W : Ω→Ω→ℝ)
    (a b : ℝ) (ha : 0<a) (hb : 0≤b) (hW : ∀ x y, 0≤W x y) (K : ℕ)
    (hout : ∀ k<K, ∀ x, bad x=k+1 → a≤ ∑ y∈badSublevel bad k, W x y)
    (hin : ∀ y, ∑ x : Ω, W x y ≤ b)
    (hE : ∑ x : Ω, (bad x:ℝ) ≤ ((K:ℝ)+1)*(Fintype.card Ω:ℝ)/2) :
    1/(2*(1+b/a)^K) ≤ finiteEventMass (fun x => bad x=0) := by
  have H := (switching_markov_sublevel bad K hE).trans
    (switching_sublevel_bound bad W a b ha hb hW K hout hin)
  have hf : 0 < (1+b/a)^K := by positivity
  have hc : 0 < (Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [finiteEventMass_badZero]
  apply (le_div_iff₀ hc).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0<2*(1+b/a)^K)).mpr
  calc
    1 * (Fintype.card Ω:ℝ) = 2*((Fintype.card Ω:ℝ)/2) := by ring
    _ ≤ 2*((1+b/a)^K*((badLevel bad 0).card:ℝ)) := mul_le_mul_of_nonneg_left H (by norm_num)
    _ = _ := by ring

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.finiteEventMass_badZero
#print axioms FarmerJohnson.CK.switching_zero_mass
