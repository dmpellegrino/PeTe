import FarmerJohnson.CKSwitchingFromDegree

/-! Switches indexed by labels are counted with multiplicity, even if
distinct labels produce the same destination configuration. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
attribute [local instance] Classical.propDecidable
variable {Ω L : Type*} [Fintype Ω] [Fintype L]

def switchLabelWeight (f : Ω→L→Ω) (w : Ω→L→ℝ) (x y : Ω) : ℝ := by
  classical
  exact ∑ l : L, if f x l=y then w x l else 0

omit [Fintype Ω] in
theorem switchLabelWeight_nonneg (f : Ω→L→Ω) (w : Ω→L→ℝ)
    (hw : ∀ x l, 0≤w x l) (x y : Ω) :
    0≤switchLabelWeight f w x y := by
  classical
  unfold switchLabelWeight
  exact Finset.sum_nonneg (fun l _ => by split_ifs <;> simp [hw])

theorem switchLabelWeight_row (f : Ω→L→Ω) (w : Ω→L→ℝ) (x : Ω) :
    (∑ y : Ω, switchLabelWeight f w x y) = ∑ l : L, w x l := by
  classical
  unfold switchLabelWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp

theorem switchLabelWeight_col (f : Ω→L→Ω) (w : Ω→L→ℝ) (y : Ω) :
    (∑ x : Ω, switchLabelWeight f w x y) =
      ∑ p : Ω×L, if f p.1 p.2=y then w p.1 p.2 else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  rfl

omit [Fintype Ω] in
theorem switchLabelWeight_decreases (bad : Ω→ℕ) (f : Ω→L→Ω) (w : Ω→L→ℝ)
    (hdec : ∀ x l, w x l≠0 → bad (f x l)<bad x)
    (x y : Ω) (hxy : bad x≤bad y) : switchLabelWeight f w x y=0 := by
  classical
  unfold switchLabelWeight
  apply Finset.sum_eq_zero
  intro l _
  by_cases h : f x l=y
  · rw [if_pos h]
    by_contra hn
    have H := hdec x l hn
    rw [h] at H
    omega
  · rw [if_neg h]

def switchCount (f : Ω→L→Ω) (valid : Ω→L→Prop) : Ω→Ω→ℝ := by
  classical
  exact switchLabelWeight f (fun x l => if valid x l then 1 else 0)

omit [Fintype Ω] in
theorem switchCount_nonneg (f : Ω→L→Ω) (valid : Ω→L→Prop) (x y : Ω) :
    0≤switchCount f valid x y := by
  classical
  exact switchLabelWeight_nonneg f _ (fun x l => by split_ifs <;> norm_num) x y

theorem switchCount_row (f : Ω→L→Ω) (valid : Ω→L→Prop) (x : Ω) :
    (∑ y : Ω, switchCount f valid x y) =
      ((Finset.univ.filter (valid x)).card:ℝ) := by
  classical
  unfold switchCount
  rw [switchLabelWeight_row]
  rw [← Finset.sum_filter]
  simp

theorem switchCount_col (f : Ω→L→Ω) (valid : Ω→L→Prop) (y : Ω) :
    (∑ x : Ω, switchCount f valid x y) =
      ((Finset.univ.filter (fun p : Ω×L => valid p.1 p.2 ∧ f p.1 p.2=y)).card:ℝ) := by
  classical
  unfold switchCount
  rw [switchLabelWeight_col]
  calc
    _ = ∑ p : Ω×L, if valid p.1 p.2 ∧ f p.1 p.2=y then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : valid p.1 p.2 <;> by_cases h' : f p.1 p.2=y <;> simp [h,h']
    _ = _ := by rw [← Finset.sum_filter]; simp

omit [Fintype Ω] in
theorem switchCount_decreases (bad : Ω→ℕ) (f : Ω→L→Ω) (valid : Ω→L→Prop)
    (hdec : ∀ x l, valid x l → bad (f x l)<bad x)
    (x y : Ω) (hxy : bad x≤bad y) : switchCount f valid x y=0 := by
  classical
  apply switchLabelWeight_decreases bad f _ _ x y hxy
  intro x l h
  apply hdec x l
  by_contra hn
  simp [hn] at h

theorem switching_zero_mass_of_labels [Nonempty Ω] (bad : Ω→ℕ)
    (f : Ω→L→Ω) (valid : Ω→L→Prop)
    (a b : ℝ) (ha : 0<a) (hb : 0≤b)
    (hdec : ∀ x l, valid x l → bad (f x l)<bad x)
    (hout : ∀ x, a*(bad x:ℝ)≤((Finset.univ.filter (valid x)).card:ℝ))
    (hin : ∀ y, ((Finset.univ.filter (fun p : Ω×L => valid p.1 p.2 ∧ f p.1 p.2=y)).card:ℝ)≤b)
    (K : ℕ) (hK : b/a≤((K:ℝ)+1)/2) :
    1/(2*(1+b/a)^K) ≤ finiteEventMass (fun x => bad x=0) := by
  classical
  refine switching_zero_mass_of_degree bad (switchCount f valid) a b ha hb
    (switchCount_nonneg f valid) (switchCount_decreases bad f valid hdec) ?_ ?_ K hK
  · intro x
    rw [switchCount_row]
    exact hout x
  · intro y
    rw [switchCount_col]
    exact hin y

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.switchLabelWeight_nonneg
#print axioms FarmerJohnson.CK.switchLabelWeight_row
#print axioms FarmerJohnson.CK.switchLabelWeight_col
#print axioms FarmerJohnson.CK.switchLabelWeight_decreases
#print axioms FarmerJohnson.CK.switchCount_nonneg
#print axioms FarmerJohnson.CK.switchCount_row
#print axioms FarmerJohnson.CK.switchCount_col
#print axioms FarmerJohnson.CK.switchCount_decreases
#print axioms FarmerJohnson.CK.switching_zero_mass_of_labels
