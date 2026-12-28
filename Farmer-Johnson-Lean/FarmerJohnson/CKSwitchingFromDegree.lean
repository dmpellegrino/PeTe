import FarmerJohnson.CKSwitchingMass

/-! The expectation bound follows directly from counting switches:
a configuration with k bad objects contributes at least a*k outgoing
switches, while each target receives at most b. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
variable {Ω : Type*} [Fintype Ω]

theorem switching_expected_count_le (bad : Ω→ℕ) (W : Ω→Ω→ℝ)
    (a b : ℝ) (ha : 0<a)
    (hout : ∀ x, a*(bad x:ℝ) ≤ ∑ y : Ω, W x y)
    (hin : ∀ y, ∑ x : Ω, W x y ≤ b) :
    ∑ x : Ω, (bad x:ℝ) ≤ (b/a)*(Fintype.card Ω:ℝ) := by
  have H : a*(∑ x : Ω, (bad x:ℝ)) ≤ b*(Fintype.card Ω:ℝ) := by
    calc
      _ = ∑ x : Ω, a*(bad x:ℝ) := Finset.mul_sum _ _ _
      _ ≤ ∑ x : Ω, ∑ y : Ω, W x y := Finset.sum_le_sum (fun x _ => hout x)
      _ = ∑ y : Ω, ∑ x : Ω, W x y := Finset.sum_comm
      _ ≤ ∑ _y : Ω, b := Finset.sum_le_sum (fun y _ => hin y)
      _ = _ := by simp [mul_comm]
  have H' : (∑ x : Ω, (bad x:ℝ)) ≤ b*(Fintype.card Ω:ℝ)/a :=
    (le_div_iff₀ ha).mpr (by simpa [mul_comm] using H)
  simpa [div_mul_eq_mul_div] using H'

theorem switching_outflow_sublevel (bad : Ω→ℕ) (W : Ω→Ω→ℝ)
    (hdec : ∀ x y, bad x≤bad y → W x y=0) (x : Ω) (k : ℕ) (hx : bad x=k+1) :
    (∑ y : Ω, W x y) = ∑ y∈badSublevel bad k, W x y := by
  classical
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro y _ hy
  apply hdec
  rw [hx]
  have h : ¬ bad y≤k := fun H => hy ((mem_badSublevel bad k y).mpr H)
  omega

theorem switching_zero_mass_of_degree [Nonempty Ω] (bad : Ω→ℕ) (W : Ω→Ω→ℝ)
    (a b : ℝ) (ha : 0<a) (hb : 0≤b) (hW : ∀ x y, 0≤W x y)
    (hdec : ∀ x y, bad x≤bad y → W x y=0)
    (hout : ∀ x, a*(bad x:ℝ) ≤ ∑ y : Ω, W x y)
    (hin : ∀ y, ∑ x : Ω, W x y ≤ b)
    (K : ℕ) (hK : b/a ≤ ((K:ℝ)+1)/2) :
    1/(2*(1+b/a)^K) ≤ finiteEventMass (fun x => bad x=0) := by
  refine switching_zero_mass bad W a b ha hb hW K ?_ hin ?_
  · intro k _ x hx
    have H := hout x
    rw [switching_outflow_sublevel bad W hdec x k hx] at H
    have hk : 1≤(bad x:ℝ) := by rw [hx]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
    exact (show a ≤ a*(bad x:ℝ) by nlinarith).trans H
  · refine (switching_expected_count_le bad W a b ha hout hin).trans ?_
    calc
      _ ≤ (((K:ℝ)+1)/2)*(Fintype.card Ω:ℝ) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by ring

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.switching_expected_count_le
#print axioms FarmerJohnson.CK.switching_outflow_sublevel
#print axioms FarmerJohnson.CK.switching_zero_mass_of_degree
