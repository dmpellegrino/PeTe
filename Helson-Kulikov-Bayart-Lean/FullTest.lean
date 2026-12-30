import CoordinateTest
noncomputable section
namespace Helson
open Real MeasureTheory
open scoped Classical
variable {n : ℕ} {p R : ℝ} {g : Fin n → ℂ → ℝ} {w : Fin n → ℂ}

def testPart (p R : ℝ) (g : ℂ → ℝ) (w : ℂ) (K : ℝ) (z : ℂ) :=
  (if R < K then max 0 (rankCoeff K * jac (-w) z) else 0) +
  (if z ∈ escapeSet p g w 4 then max 0 (radialTest p (g z) z) else 0)

def testCost (p R : ℝ) (g : ℂ → ℝ) (w : ℂ) (K : ℝ) (z : ℂ) :=
  if z ∈ escapeSet p g w 4 then max 0 (-log (g z * diskV p z))
  else if R < K then 4*(rankCoeff K*(K/jac (-w) z)^((1:ℝ)/4)) else 0

def parts (p R : ℝ) (g : Fin n → ℂ → ℝ) (w : Fin n → ℂ) (j : Fin n) :=
  testPart p R (g j) (w j) (diskK w j)
def costs (p R : ℝ) (g : Fin n → ℂ → ℝ) (w : Fin n → ℂ) (j : Fin n) :=
  testCost p R (g j) (w j) (diskK w j)
def coordSum (f : Fin n → ℂ → ℝ) (y : Fin n → ℂ) := ∑ j, f j (y j)
def fullTest (p R : ℝ) (g : Fin n → ℂ → ℝ) (w : Fin n → ℂ) (y : Fin n → ℂ) :=
  orbitTest (tensorDensity g) y + coordSum (parts p R g w) y

theorem part_pos (p R : ℝ) (g : ℂ → ℝ) (w : ℂ) (K : ℝ) (z : ℂ) :
    0 ≤ testPart p R g w K z := by
  unfold testPart
  split_ifs <;> positivity

theorem full_ge (y : Fin n → ℂ) :
    orbitTest (tensorDensity g) y ≤ fullTest p R g w y :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => part_pos _ _ _ _ _ _)

theorem full_bound (hr : 1 ≤ R) (hw : ∀ j, ‖w j‖ < 1) (hg : ∀ j z, 0 ≤ g j z)
    {y : Fin n → ℂ} (hy : ∀ j, ‖y j‖ < 1) :
    escapeW p R g w y ≤ max (log (cutoff R)/2) (log (fullTest p R g w y)) +
      coordSum (costs p R g w) y := by
  have ha (j) : testPart p R (g j) (w j) (diskK w j) (y j) ≤ fullTest p R g w y := by
    have hs : parts p R g w j (y j) ≤ coordSum (parts p R g w) y :=
      Finset.single_le_sum (f := fun i => parts p R g w i (y i))
        (fun i _ => part_pos _ _ _ _ _ _) (Finset.mem_univ j)
    exact hs.trans (le_add_of_nonneg_left (zero_le_one.trans (test_one _ _)))
  refine coordinate_test_bound (v := fun j => jac (-w j) (y j)) hr
    ((test_one _ _).trans (full_ge y)) hy ?_ ?_
  · intro j hj
    constructor
    · have hn : ‖-w j‖ < 1 := by rw [norm_neg]; exact hw j
      have he := phi_left hn (hy j).le
      rw [neg_neg,show phi (-w j) (y j) = shift (w j) (y j) by
        simp [phi,shift,sub_eq_add_neg,add_comm]] at he
      change 4 < recentered p (g j) (w j) (shift (w j) (y j)) at hj
      rw [recentered,he] at hj
      exact lt_of_le_of_ne (hg j _) (fun h => by rw [← h,mul_zero] at hj; norm_num at hj)
    · apply le_trans _ (ha j)
      rw [testPart,if_pos hj]
      exact (le_max_right _ _).trans (le_add_of_nonneg_left (by split <;> positivity))
  · intro j hj
    refine ⟨jac_pos (by rw [norm_neg]; exact hw j) (hy j).le, le_trans ?_ (ha j)⟩
    rw [testPart,if_pos hj]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right (by split <;> positivity))

#print axioms full_bound
end Helson
