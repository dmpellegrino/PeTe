import CyclicBH_V08
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Finite exponential-moment argument for the random-sign estimate in Lemma 6.1. -/
set_option maxHeartbeats 30000
namespace CyclicBH
open Finset

def signReal (b : Bool) : ℝ := if b then 1 else -1

lemma signReal_abs (b : Bool) : |signReal b| = 1 := by
  cases b <;> norm_num [signReal]

private lemma sign_exp_sum (x : ℝ) :
    (∑ b : Bool, Real.exp (signReal b * x)) = 2 * Real.cosh x := by
  rw [Fintype.sum_bool, Real.cosh_eq]
  simp [signReal]
  ring

theorem finiteSignMGF {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (t : ℝ) :
    (∑ ε : I → Bool, Real.exp (∑ i, signReal (ε i) * (t * a i))) ≤
      (Fintype.card (I → Bool) : ℝ) * Real.exp ((Fintype.card I : ℝ) * t^2 / 2) := by
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun (i : I) (b : Bool) => Real.exp (signReal b * (t * a i)))]
  simp_rw [sign_exp_sum]
  calc
    _ ≤ ∏ _i : I, 2 * Real.exp (t^2 / 2) := by
      apply prod_le_prod
      · intro i _
        rw [← sign_exp_sum]
        positivity
      · intro i _
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
        have h : (a i)^2 ≤ 1 := by
          rw [← sq_abs]
          exact (pow_le_one₀ (abs_nonneg _) (ha i))
        have hh := mul_le_mul_of_nonneg_left h (sq_nonneg t)
        rw [mul_pow]
        exact div_le_div_of_nonneg_right (by simpa using hh) (by norm_num)
    _ = _ := by
      rw [prod_const, card_univ, mul_pow, ← Real.exp_nat_mul]
      simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_div_assoc]

/-- Simultaneous one-sided bounds for an arbitrary finite family of real rows. -/
theorem finiteSignOneSided {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Nonempty J] (a : J → I → ℝ) (ha : ∀ j i, |a j i| ≤ 1)
    (t : ℝ) (ht : 0 < t) :
    ∃ ε : I → Bool, ∀ j, (∑ i, signReal (ε i) * a j i) ≤
        (Real.log (Fintype.card J) + (Fintype.card I : ℝ) * t^2 / 2) / t := by
  let F (ε : I → Bool) (j : J) := Real.exp (∑ i, signReal (ε i) * (t * a j i))
  let B := (Fintype.card J : ℝ) * Real.exp ((Fintype.card I : ℝ) * t^2 / 2)
  have hsum : ∑ ε, ∑ j, F ε j ≤ ∑ _ε : I → Bool, B := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _j : J, (Fintype.card (I → Bool) : ℝ) *
        Real.exp ((Fintype.card I : ℝ) * t^2 / 2) :=
          sum_le_sum (fun j _ => finiteSignMGF (a j) (ha j) t)
      _ = _ := by simp [B, nsmul_eq_mul]; ring
  obtain ⟨ε, _, he⟩ := exists_le_of_sum_le (f := fun ε => ∑ j, F ε j)
    (g := fun _ => B) (s := univ) univ_nonempty hsum
  refine ⟨ε, fun j => ?_⟩
  have h : F ε j ≤ B := (single_le_sum (f := F ε) (fun k _ => (Real.exp_pos _).le)
    (mem_univ j)).trans he
  have hJ : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hB : B = Real.exp (Real.log (Fintype.card J) +
      (Fintype.card I : ℝ) * t^2 / 2) := by
    unfold B
    rw [Real.exp_add, Real.exp_log hJ]
  rw [hB] at h
  have hh := Real.exp_le_exp.mp h
  change (∑ i, signReal (ε i) * (t * a j i)) ≤ _ at hh
  have hmul : (∑ i, signReal (ε i) * (t * a j i)) =
      (∑ i, signReal (ε i) * a j i) * t := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  rw [hmul] at hh
  exact (le_div_iff₀ ht).mpr hh

/-- The optimized finite signing bound for real rows. -/
theorem finiteSignReal {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [Nonempty J] (a : J → I → ℝ) (ha : ∀ j i, |a j i| ≤ 1)
    (L : ℝ) (hL : 0 < L) (hlog : Real.log (Fintype.card J) ≤ L) :
    ∃ ε : I → Bool, ∀ j, (∑ i, signReal (ε i) * a j i) ≤
      Real.sqrt (2 * (Fintype.card I : ℝ) * L) := by
  let M : ℝ := Fintype.card I
  have hM : 0 < M := by unfold M; exact_mod_cast (Fintype.card_pos (α := I))
  let t := Real.sqrt (2*L/M)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t^2 = 2*L/M := Real.sq_sqrt (by positivity)
  obtain ⟨ε, hε⟩ := finiteSignOneSided a ha t ht
  refine ⟨ε, fun j => (hε j).trans ?_⟩
  change (Real.log (Fintype.card J) + M*t^2/2)/t ≤ Real.sqrt (2*M*L)
  have hs : 0 ≤ M*t := by positivity
  have he : (M*t)^2 = 2*M*L := by
    rw [mul_pow, ht2]
    field_simp
  have hroot : Real.sqrt (2*M*L) = M*t := by rw [← he, Real.sqrt_sq hs]
  rw [hroot, div_le_iff₀ ht]
  have hMT : M*t^2 = 2*L := by rw [ht2]; field_simp
  nlinarith only [hMT, hlog]

/-- Complex version of the finite random-sign estimate. -/
theorem finiteSignComplex {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype X] [Nonempty X] (a : I → X → ℂ) (ha : ∀ i x, ‖a i x‖ ≤ 1) :
    ∃ ε : I → Bool, ∀ x, ‖∑ i, (signReal (ε i) : ℂ) * a i x‖ ≤
      2 * Real.sqrt ((Fintype.card I : ℝ) * Real.log (8 * Fintype.card X)) := by
  let A (j : X × Bool × Bool) (i : I) : ℝ :=
    signReal j.2.2 * (if j.2.1 then (a i j.1).re else (a i j.1).im)
  have hA (j : X × Bool × Bool) (i : I) : |A j i| ≤ 1 := by
    unfold A
    rw [abs_mul, signReal_abs, one_mul]
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans (ha i j.1)
    · exact (Complex.abs_im_le_norm _).trans (ha i j.1)
  let L : ℝ := Real.log (8 * Fintype.card X)
  have hX : 1 ≤ (Fintype.card X : ℝ) := by exact_mod_cast (Fintype.card_pos (α := X))
  have hL : 0 < L := by unfold L; exact Real.log_pos (by linarith)
  have hc : Real.log (Fintype.card (X × Bool × Bool)) ≤ L := by
    unfold L
    simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    exact Real.log_le_log (by positivity) (by linarith)
  obtain ⟨ε, hε⟩ := finiteSignReal A hA L hL hc
  refine ⟨ε, fun x => ?_⟩
  let z : ℂ := ∑ i, (signReal (ε i) : ℂ) * a i x
  let R := Real.sqrt (2*(Fintype.card I : ℝ)*L)
  have hre : z.re = ∑ i, signReal (ε i) * (a i x).re := by
    change Complex.reLm (∑ i, (signReal (ε i) : ℂ) * a i x) = _
    rw [map_sum]
    simp [Complex.mul_re]
  have him : z.im = ∑ i, signReal (ε i) * (a i x).im := by
    change Complex.imLm (∑ i, (signReal (ε i) : ℂ) * a i x) = _
    rw [map_sum]
    simp [Complex.mul_im]
  have hg (b c : Bool) := hε (x,b,c)
  have hr₁ : z.re ≤ R := by
    rw [hre]
    simpa [A, signReal, R] using hg true true
  have hr₂ : -z.re ≤ R := by
    rw [hre, ← sum_neg_distrib]
    simpa [A, signReal, R, mul_neg, neg_mul] using hg true false
  have hi₁ : z.im ≤ R := by
    rw [him]
    simpa [A, signReal, R] using hg false true
  have hi₂ : -z.im ≤ R := by
    rw [him, ← sum_neg_distrib]
    simpa [A, signReal, R, mul_neg, neg_mul] using hg false false
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = 2*(Fintype.card I : ℝ)*L := Real.sq_sqrt (by positivity)
  have hrs : z.re^2 ≤ R^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr₁) (by linarith only [hr₂] : 0 ≤ R + z.re)]
  have his : z.im^2 ≤ R^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hi₁) (by linarith only [hi₂] : 0 ≤ R + z.im)]
  change ‖z‖ ≤ 2 * Real.sqrt ((Fintype.card I : ℝ) * L)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [hrs, his, hR2]

end CyclicBH
#print axioms CyclicBH.finiteSignComplex
#print axioms CyclicBH.finiteSignReal
#print axioms CyclicBH.finiteSignMGF
#print axioms CyclicBH.finiteSignOneSided
