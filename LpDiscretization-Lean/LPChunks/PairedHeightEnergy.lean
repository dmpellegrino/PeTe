import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

namespace PTPaired

/-- A nonzero band approximation with error at most t/4 comes
from an original coordinate in the enlarged height interval. -/
theorem height_of_nonzero_approx (z x t : ℝ)
    (hx : |x-z| ≤ t/4) (hband : t/2 ≤ |x| ∧ |x| ≤ 2*t) :
    t/4 ≤ |z| ∧ |z| ≤ 3*t := by
  have h1 : |x| ≤ |x-z|+|z| := by
    calc
      |x| = |(x-z)+z| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have h2 : |z| ≤ |x-z|+|x| := by
    calc
      |z| = |x+(z-x)| := by congr 1; ring
      _ ≤ |x|+|z-x| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm z x, add_comm]
  have ht : 0 ≤ t := by linarith only [hx, abs_nonneg (x-z)]
  constructor <;> linarith only [h1,h2,hx,hband.1,hband.2,ht]

/-- The difference of the two band functions can only be supported
on original coordinates of the enlarged height interval. -/
theorem paired_nonzero_height (f : ℝ → ℝ) (z x y t : ℝ)
    (hx : |x-z| ≤ t/4) (hy : |y-z| ≤ t/4)
    (hf : ∀ r, f r ≠ 0 → t/2 ≤ |r| ∧ |r| ≤ 2*t)
    (hne : f x-f y ≠ 0) :
    t/4 ≤ |z| ∧ |z| ≤ 3*t := by
  by_cases h : f x = 0
  · have h' : f y ≠ 0 := by
      intro hzero
      exact hne (by rw [h,hzero,sub_self])
    exact height_of_nonzero_approx z y t hy (hf y h')
  · exact height_of_nonzero_approx z x t hx (hf x h)

/-- Counting the actual coordinates in a height interval using their
p-moment, as in the proof of the paired-band estimate. -/
theorem height_card_from_moment {I : Type*} (H : Finset I)
    (z : I → ℝ) (p t : ℝ) (hp : 0 < p) (ht : 0 < t)
    (hH : ∀ i ∈ H, t/4 ≤ |z i|) :
    (H.card : ℝ) ≤ (∑ i ∈ H, |z i|^p)/(t/4)^p := by
  have hpos : 0 < (t/4 : ℝ)^p :=
    Real.rpow_pos_of_pos (by linarith only [ht]) _
  apply (le_div_iff₀ hpos).2
  calc
    _ = ∑ _i ∈ H, (t/4 : ℝ)^p := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i hi =>
      Real.rpow_le_rpow (by linarith only [ht]) (hH i hi) hp.le)

/-- Sum of the squared energies of the actual record vectors.
Pairwise disjointness is used coordinate by coordinate, without a
factor equal to the number of records. The geometric construction
of those disjoint records is a separate obligation. -/
theorem paired_record_energy {I C : Type*} [Fintype I] [Fintype C]
    (H : Finset I) (z : I → ℝ) (b : C → I → ℝ) (p t A : ℝ)
    (hp : 0 < p) (ht : 0 < t) (hA : 0 ≤ A)
    (hH : ∀ i ∈ H, t/4 ≤ |z i|)
    (hzero : ∀ i ∉ H, ∀ c, b c i = 0)
    (hb : ∀ c i, |b c i| ≤ A)
    (hdisj : ∀ c d i, b c i ≠ 0 → b d i ≠ 0 → c = d) :
    (∑ c, ∑ i, (b c i)^2) ≤
      ((∑ i ∈ H, |z i|^p)/(t/4)^p)*A^2 := by
  classical
  have hcoord (i : I) : (∑ c, (b c i)^2) ≤ A^2 := by
    by_cases hex : ∃ c, b c i ≠ 0
    · obtain ⟨c,hc⟩ := hex
      have hsingle : (∑ d, (b d i)^2) = (b c i)^2 := by
        apply Finset.sum_eq_single c
        · intro d _ hdc
          have hd : b d i = 0 := by
            by_contra hn
            exact hdc (hdisj d c i hn hc)
          simp [hd]
        · simp
      rw [hsingle]
      have hh := hb c i
      have hmul := mul_nonneg (sub_nonneg.mpr hh)
        (add_nonneg hA (abs_nonneg (b c i)))
      rw [← sq_abs (b c i)]
      nlinarith only [hmul]
    · have hz (c : C) : b c i = 0 := by
        by_contra hn
        exact hex ⟨c,hn⟩
      simpa [hz] using (sq_nonneg A)
  have hsum : (∑ i ∈ H, ∑ c, (b c i)^2) = ∑ i : I, ∑ c, (b c i)^2 := by
    apply Finset.sum_subset (Finset.subset_univ H)
    intro i _ hi
    simp [hzero i hi]
  calc
    _ = ∑ i : I, ∑ c, (b c i)^2 := by rw [Finset.sum_comm]
    _ = ∑ i ∈ H, ∑ c, (b c i)^2 := hsum.symm
    _ ≤ ∑ _i ∈ H, A^2 := Finset.sum_le_sum (fun i _ => hcoord i)
    _ = (H.card : ℝ)*A^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (height_card_from_moment H z p t hp ht hH) (sq_nonneg A)

#print axioms height_of_nonzero_approx
#print axioms paired_nonzero_height
#print axioms height_card_from_moment
#print axioms paired_record_energy

end PTPaired

