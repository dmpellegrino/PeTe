import KernelF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace TypicalBH
open Real Finset

lemma chordF {q : ℕ} (hq : 0 < q) {a b : Fin q} (hab : a ≠ b) :
    2 / (q:ℝ) ≤ ‖(Circle.exp (π*a.val/q) / Circle.exp (π*b.val/q) : Circle).val - 1‖ := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have ha : (a.val:ℝ) < q := by exact_mod_cast a.isLt
  have hb : (b.val:ℝ) < q := by exact_mod_cast b.isLt
  have hu : |(a.val:ℝ) - b.val| ≤ q := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) a.val],
    by linarith [Nat.cast_nonneg (α := ℝ) b.val]⟩
  have hl : 1 ≤ |(a.val:ℝ) - b.val| := by
    rcases lt_or_gt_of_ne hab with h|h
    · have he : (a.val:ℝ) + 1 ≤ b.val := by exact_mod_cast (show a.val+1 ≤ b.val from h)
      exact le_abs.mpr (Or.inr (by linarith))
    · have he : (b.val:ℝ) + 1 ≤ a.val := by exact_mod_cast (show b.val+1 ≤ a.val from h)
      exact le_abs.mpr (Or.inl (by linarith))
  let t := π*a.val/q - π*b.val/q
  have eq : |t / 2| = π * |(a.val:ℝ) - b.val| / q / 2 := by
    unfold t
    rw [← sub_div, ← mul_sub, abs_div, abs_div, abs_mul, abs_of_pos pi_pos,
      abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht : |t / 2| ≤ π / 2 := by
    rw [eq]
    gcongr
    exact (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hu pi_pos.le)
  have hs := Real.mul_abs_le_abs_sin ht
  rw [eq] at hs
  rw [← Circle.exp_sub]
  change _ ≤ ‖(Circle.exp t : ℂ)-1‖
  rw [Circle.coe_exp, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
  field_simp
  nlinarith

theorem alphabetF {d q : ℕ} (hq : 0 < q) :
    ∃ z : (Fin d → Fin q) → Fin (d+1) → Circle, ∀ a b, a ≠ b →
    ‖∑ j, ((z a j / z b j : Circle) : ℂ)‖ / ((d+1:ℕ):ℝ) ≤
      exp (-(1 / (100*((d:ℝ)+1)^2*(q:ℝ)^2))) := by
  let z := fun a : Fin d → Fin q => Fin.cons (α := fun _ => Circle) 1
    (fun i => Circle.exp (π*(a i).val/q))
  refine ⟨z, ?_⟩
  intro a b hab
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := not_forall.mp (mt funext hab)
  let w := fun i => ((z a (Fin.succ i) / z b (Fin.succ i) : Circle) : ℂ)
  have hw (j) : ‖w j‖ = 1 := Circle.norm_coe _
  have hh : 2 / (q:ℝ) ≤ ‖w i - 1‖ := by
    simpa only [w,z,Fin.cons_succ] using chordF hq hi
  have hpar := parallelogram_law_with_norm ℝ (w i) 1
  rw [hw, norm_one] at hpar
  have hd : ‖w i + 1‖ ≤ 2 - 1/(q:ℝ)^2 := by
    have hs := pow_le_pow_left₀ (by positivity) hh 2
    rw [div_pow, show (2:ℝ)^2 / (q:ℝ)^2 = 4*(1/(q:ℝ)^2) by ring] at hs
    nlinarith [sq_nonneg (‖w i + 1‖ - 2)]
  have hsum : ‖∑ j, ((z a j / z b j : Circle) : ℂ)‖ ≤ ((d:ℝ)+1) - 1/(q:ℝ)^2 := by
    rw [Fin.sum_univ_succ]
    have hzero : ((z a 0 / z b 0 : Circle) : ℂ) = 1 := by simp [z]
    rw [hzero]
    change ‖1 + ∑ j, w j‖ ≤ _
    rw [← add_sum_erase _ w (mem_univ i), ← add_assoc, add_comm 1]
    have hrest := norm_sum_le (univ.erase i) w
    simp only [hw, sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin, Nat.cast_sub (show 1 ≤ d from Nat.zero_lt_of_lt i.isLt),
      Nat.cast_one] at hrest
    exact (norm_add_le _ _).trans (by linarith)
  push_cast
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans
    (le_trans ?_ (Real.add_one_le_exp _))
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

#print axioms alphabetF
end TypicalBH
