import FarmerJohnson.K33Definitions

/-! The exact denominator of the six same-side pairs in the K₃,₃ test.
The argument is valid for every real p ≥ 1, with no sorting assumption
on the original scalar contraction. -/

noncomputable section
open scoped BigOperators

namespace FarmerJohnson.K33

/-- Factor off a single power, also at x=0 when p≥1. -/
theorem rpow_factor_of_one_le (p x : ℝ) (hp : 1 ≤ p) (hx : 0 ≤ x) :
    Real.rpow x p = x * Real.rpow x (p-1) := by
  by_cases hzero : x=0
  · subst x
    change (0 : ℝ)^p = 0*(0 : ℝ)^(p-1)
    rw [Real.zero_rpow (by linarith : p ≠ 0), zero_mul]
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hzero)
    change x^p = x*x^(p-1)
    calc
      _ = x^(1+(p-1)) := by ring_nf
      _ = x^(1 : ℝ)*x^(p-1) := Real.rpow_add hxpos 1 (p-1)
      _ = _ := by rw [Real.rpow_one]

/-- Superadditivity of the p-th power on nonnegative numbers. -/
theorem rpow_pair_le (p x y : ℝ) (hp : 1 ≤ p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.rpow x p + Real.rpow y p ≤ Real.rpow (x+y) p := by
  have hpow : 0 ≤ p-1 := by linarith
  have hxx := Real.rpow_le_rpow hx (show x ≤ x+y by linarith) hpow
  have hyy := Real.rpow_le_rpow hy (show y ≤ x+y by linarith) hpow
  rw [rpow_factor_of_one_le p x hp hx, rpow_factor_of_one_le p y hp hy,
    rpow_factor_of_one_le p (x+y) hp (add_nonneg hx hy)]
  calc
    _ ≤ x*Real.rpow (x+y) (p-1)+y*Real.rpow (x+y) (p-1) :=
      add_le_add (mul_le_mul_of_nonneg_left hxx hx) (mul_le_mul_of_nonneg_left hyy hy)
    _ = _ := by ring

/-- For an ordered triple, the sum of powers of its three pairwise
increments is at most twice the p-th power of the range. -/
theorem ordered_three_rpow_le (p a b c : ℝ) (hp : 1 ≤ p)
    (hab : a ≤ b) (hbc : b ≤ c) :
    Real.rpow |a-b| p + Real.rpow |a-c| p + Real.rpow |b-c| p ≤
      2*Real.rpow (c-a) p := by
  have h1 := rpow_pair_le p (b-a) (c-b) hp (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc)
  rw [show b-a+(c-b)=c-a by ring] at h1
  rw [abs_sub_comm a b, abs_sub_comm a c, abs_sub_comm b c,
    abs_of_nonneg (sub_nonneg.mpr hab),
    abs_of_nonneg (sub_nonneg.mpr (hab.trans hbc)),
    abs_of_nonneg (sub_nonneg.mpr hbc)]
  linarith

def upper3 (a b c : ℝ) : ℝ := max (max a b) c
def lower3 (a b c : ℝ) : ℝ := min (min a b) c

/-- Reorder the three values in all six possible ways. -/
theorem three_rpow_le (p a b c : ℝ) (hp : 1 ≤ p) :
    Real.rpow |a-b| p + Real.rpow |a-c| p + Real.rpow |b-c| p ≤
      2*Real.rpow (upper3 a b c-lower3 a b c) p := by
  unfold upper3 lower3
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · rw [max_eq_right hab, max_eq_right hbc, min_eq_left hab, min_eq_left (hab.trans hbc)]
      exact ordered_three_rpow_le p a b c hp hab hbc
    · have hcb : c ≤ b := le_of_not_ge hbc
      by_cases hac : a ≤ c
      · rw [max_eq_right hab, max_eq_left hcb, min_eq_left hab, min_eq_left hac]
        have h := ordered_three_rpow_le p a c b hp hac hcb
        rw [abs_sub_comm c b] at h
        linarith
      · have hca : c ≤ a := le_of_not_ge hac
        rw [max_eq_right hab, max_eq_left (hca.trans hab), min_eq_left hab, min_eq_right hca]
        have h := ordered_three_rpow_le p c a b hp hca hab
        rw [abs_sub_comm c a, abs_sub_comm c b] at h
        linarith
  · have hba : b ≤ a := le_of_not_ge hab
    by_cases hac : a ≤ c
    · rw [max_eq_left hba, max_eq_right hac, min_eq_right hba, min_eq_left (hba.trans hac)]
      have h := ordered_three_rpow_le p b a c hp hba hac
      rw [abs_sub_comm b a] at h
      linarith
    · have hca : c ≤ a := le_of_not_ge hac
      by_cases hbc : b ≤ c
      · rw [max_eq_left hba, max_eq_left hca, min_eq_right hba, min_eq_left hbc]
        have h := ordered_three_rpow_le p b c a hp hbc hca
        rw [abs_sub_comm b a, abs_sub_comm c a] at h
        linarith
      · have hcb : c ≤ b := le_of_not_ge hbc
        rw [max_eq_left hba, max_eq_left hca, min_eq_right hba, min_eq_right hcb]
        have h := ordered_three_rpow_le p c b a hp hcb hba
        rw [abs_sub_comm c b, abs_sub_comm c a, abs_sub_comm b a] at h
        linarith

theorem lower3_le_upper3 (a b c : ℝ) : lower3 a b c ≤ upper3 a b c :=
  (min_le_left _ _).trans ((min_le_left _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _)))

/-- Each endpoint of a triple is attained by one of its entries. -/
theorem upper3_mem (a b c : ℝ) :
    upper3 a b c = a ∨ upper3 a b c = b ∨ upper3 a b c = c := by
  unfold upper3
  rcases le_total (max a b) c with h | h
  · exact Or.inr (Or.inr (max_eq_right h))
  · rw [max_eq_left h]
    rcases le_total a b with h' | h'
    · exact Or.inr (Or.inl (max_eq_right h'))
    · exact Or.inl (max_eq_left h')

theorem lower3_mem (a b c : ℝ) :
    lower3 a b c = a ∨ lower3 a b c = b ∨ lower3 a b c = c := by
  unfold lower3
  rcases le_total (min a b) c with h | h
  · rw [min_eq_left h]
    rcases le_total a b with h' | h'
    · exact Or.inl (min_eq_left h')
    · exact Or.inr (Or.inl (min_eq_right h'))
  · exact Or.inr (Or.inr (min_eq_right h))


/-- Expand the actual six unordered same-side terms of the weighted test. -/
theorem side_scalar_sum_eq (p : ℝ) (g : Fin 6 → ℝ) :
    scalarSum sideWeights p g =
      Real.rpow |g 0-g 1| p + Real.rpow |g 0-g 2| p + Real.rpow |g 1-g 2| p +
      (Real.rpow |g 3-g 4| p + Real.rpow |g 3-g 5| p + Real.rpow |g 4-g 5| p) := by
  simp (disch := decide) only [scalarSum, sideWeights, Fin.sum_univ_succ,
    Fin.sum_univ_zero, if_pos, if_neg, zero_mul, one_mul, add_zero, zero_add]
  have h1 : Fin.succ (0 : Fin 5) = (1 : Fin 6) := by decide
  have h2 : (0 : Fin 4).succ.succ = (2 : Fin 6) := by decide
  have h3 : (0 : Fin 3).succ.succ.succ = (3 : Fin 6) := by decide
  have h4 : (0 : Fin 2).succ.succ.succ.succ = (4 : Fin 6) := by decide
  have h5 : (0 : Fin 1).succ.succ.succ.succ.succ = (5 : Fin 6) := by decide
  simp only [h1, h2, h3, h4, h5]
  ring

/-- The cross-edge conditions imply that the two separately ordered
ranges sum to at most two. -/
theorem side_range_sum_le_two (g : Fin 6 → ℝ) (hg : ScalarContraction g) :
    (upper3 (g 0) (g 1) (g 2)-lower3 (g 0) (g 1) (g 2)) +
      (upper3 (g 3) (g 4) (g 5)-lower3 (g 3) (g 4) (g 5)) ≤ 2 := by
  have hcross (i j : Fin 6) (hi : i.val < 3) (hj : 3 ≤ j.val) :
      -1 ≤ g i-g j ∧ g i-g j ≤ 1 := by
    have hne : i ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      omega
    have hd : i.val/3 ≠ j.val/3 := by omega
    have hdist : graphDist i j = 1 := by simp [graphDist, hne, hd]
    have h := hg i j
    rw [hdist, Nat.cast_one] at h
    exact abs_le.mp h
  have h03 := hcross 0 3 (by decide) (by decide)
  have h04 := hcross 0 4 (by decide) (by decide)
  have h05 := hcross 0 5 (by decide) (by decide)
  have h13 := hcross 1 3 (by decide) (by decide)
  have h14 := hcross 1 4 (by decide) (by decide)
  have h15 := hcross 1 5 (by decide) (by decide)
  have h23 := hcross 2 3 (by decide) (by decide)
  have h24 := hcross 2 4 (by decide) (by decide)
  have h25 := hcross 2 5 (by decide) (by decide)
  have hpq : upper3 (g 0) (g 1) (g 2)-lower3 (g 3) (g 4) (g 5) ≤ 1 := by
    rcases upper3_mem (g 0) (g 1) (g 2) with h | h | h <;>
      rcases lower3_mem (g 3) (g 4) (g 5) with h' | h' | h' <;>
      rw [h, h'] <;>
      linarith only [h03.2,h04.2,h05.2,h13.2,h14.2,h15.2,h23.2,h24.2,h25.2]
  have hqp : upper3 (g 3) (g 4) (g 5)-lower3 (g 0) (g 1) (g 2) ≤ 1 := by
    rcases upper3_mem (g 3) (g 4) (g 5) with h | h | h <;>
      rcases lower3_mem (g 0) (g 1) (g 2) with h' | h' | h' <;>
      rw [h, h'] <;>
      linarith only [h03.1,h04.1,h05.1,h13.1,h14.1,h15.1,h23.1,h24.1,h25.1]
  linarith

/-- The manuscript scalar-test bound on the six same-side pairs, for
every real p≥1, applied to an arbitrary scalar contraction. -/
theorem side_scalar_le (p : ℝ) (hp : 1 ≤ p) (g : Fin 6 → ℝ)
    (hg : ScalarContraction g) :
    scalarSum sideWeights p g ≤ 2*Real.rpow 2 p := by
  let r := upper3 (g 0) (g 1) (g 2)-lower3 (g 0) (g 1) (g 2)
  let s := upper3 (g 3) (g 4) (g 5)-lower3 (g 3) (g 4) (g 5)
  have hr : 0 ≤ r := sub_nonneg.mpr (lower3_le_upper3 _ _ _)
  have hs : 0 ≤ s := sub_nonneg.mpr (lower3_le_upper3 _ _ _)
  have hrs : r+s ≤ 2 := side_range_sum_le_two g hg
  have hP := three_rpow_le p (g 0) (g 1) (g 2) hp
  have hQ := three_rpow_le p (g 3) (g 4) (g 5) hp
  rw [side_scalar_sum_eq]
  calc
    _ ≤ 2*Real.rpow r p + 2*Real.rpow s p := add_le_add hP hQ
    _ = 2*(Real.rpow r p + Real.rpow s p) := by ring
    _ ≤ 2*Real.rpow (r+s) p :=
      mul_le_mul_of_nonneg_left (rpow_pair_le p r s hp hr hs) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (add_nonneg hr hs) hrs (by linarith)) (by norm_num)

/-- A concrete contraction attaining the bound: the singleton at zero
has value -1, its two companions +1, and the opposite side zero. -/
def sideAttaining (i : Fin 6) : ℝ :=
  if i=0 then -1 else if i.val<3 then 1 else 0

theorem sideAttaining_contraction : ScalarContraction sideAttaining := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [sideAttaining, graphDist]

theorem sideAttaining_scalar_sum (p : ℝ) (hp : 1 ≤ p) :
    scalarSum sideWeights p sideAttaining = 2*Real.rpow 2 p := by
  rw [side_scalar_sum_eq]
  simp (disch := decide) only [sideAttaining, if_pos, if_neg]
  norm_num [Real.zero_rpow (by linarith : p ≠ 0)]; ring

/-- The denominator in the actual weighted test equals exactly
2·2ᵖ, not merely an upper estimate. -/
theorem side_denominator_eq (p : ℝ) (hp : 1 ≤ p) :
    denominator sideWeights p = 2*Real.rpow 2 p := by
  apply le_antisymm
  · exact denominator_le sideWeights p _ (fun g hg => side_scalar_le p hp g hg)
  · rw [← sideAttaining_scalar_sum p hp]
    exact denominator_ge_scalar sideWeights sideWeights_nonneg p (by linarith)
      sideAttaining sideAttaining_contraction

end FarmerJohnson.K33

#print axioms FarmerJohnson.K33.rpow_factor_of_one_le
#print axioms FarmerJohnson.K33.rpow_pair_le
#print axioms FarmerJohnson.K33.ordered_three_rpow_le
#print axioms FarmerJohnson.K33.three_rpow_le
#print axioms FarmerJohnson.K33.lower3_le_upper3
#print axioms FarmerJohnson.K33.upper3_mem
#print axioms FarmerJohnson.K33.lower3_mem

#print axioms FarmerJohnson.K33.side_scalar_sum_eq
#print axioms FarmerJohnson.K33.side_range_sum_le_two
#print axioms FarmerJohnson.K33.side_scalar_le
#print axioms FarmerJohnson.K33.sideAttaining_contraction
#print axioms FarmerJohnson.K33.sideAttaining_scalar_sum
#print axioms FarmerJohnson.K33.side_denominator_eq

end
