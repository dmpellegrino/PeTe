import CyclicBH_V10
import Mathlib.Analysis.Real.Pi.Bounds
namespace CyclicBH
open Finset
open scoped ComplexConjugate
theorem baseRangeReal {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
    (a : ℝ) (f : I → X → ℝ) (M : ℝ) (hzero : ∀ i, ∑ x, f i x = 0)
    (h : ∀ z : I → X, |a + ∑ i, f i (z i)| ≤ M) :
    ∀ z : I → X, ∑ i, |f i (z i)| ≤ 2*M := by
  have maxEx (i : I) : ∃ y, ∀ x, f i x ≤ f i y := by
    obtain ⟨y, _, hy⟩ := exists_max_image univ (f i) univ_nonempty
    exact ⟨y, fun x => hy x (mem_univ _)⟩
  have minEx (i : I) : ∃ y, ∀ x, f i y ≤ f i x := by
    obtain ⟨y, _, hy⟩ := exists_min_image univ (f i) univ_nonempty
    exact ⟨y, fun x => hy x (mem_univ _)⟩
  choose u hu using maxEx
  choose v hv using minEx
  have hq : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu0 (i : I) : 0 ≤ f i (u i) := by
    have hh := sum_le_sum (s := univ) (fun x _ => hu i x)
    rw [hzero, sum_const, card_univ, nsmul_eq_mul] at hh
    exact nonneg_of_mul_nonneg_right hh hq
  have hv0 (i : I) : f i (v i) ≤ 0 := by
    have hh := sum_le_sum (s := univ) (fun x _ => hv i x)
    rw [hzero, sum_const, card_univ, nsmul_eq_mul] at hh
    exact nonpos_of_mul_nonpos_right hh hq
  intro z
  calc
    _ ≤ ∑ i, (f i (u i) - f i (v i)) := by
      apply sum_le_sum
      intro i _
      rw [abs_le]
      constructor <;> linarith only [hu i (z i), hv i (z i), hu0 i, hv0 i]
    _ = (∑ i, f i (u i)) - ∑ i, f i (v i) := by rw [sum_sub_distrib]
    _ ≤ _ := by linarith only [(abs_le.mp (h u)).2, (abs_le.mp (h v)).1]

theorem baseRangeComplex {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
    (a : ℂ) (f : I → X → ℂ) (M : ℝ) (hzero : ∀ i, ∑ x, f i x = 0)
    (h : ∀ z : I → X, ‖a + ∑ i, f i (z i)‖ ≤ M) :
    ∀ z : I → X, ∑ i, ‖f i (z i)‖ ≤ 4*M := by
  have hr := baseRangeReal a.re (fun i x => (f i x).re) M
    (fun i => by rw [← Complex.re_sum, hzero, Complex.zero_re])
    (fun z => by
      rw [← Complex.re_sum, ← Complex.add_re]
      exact (Complex.abs_re_le_norm _).trans (h z))
  have hi := baseRangeReal a.im (fun i x => (f i x).im) M
    (fun i => by rw [← Complex.im_sum, hzero, Complex.zero_im])
    (fun z => by
      rw [← Complex.im_sum, ← Complex.add_im]
      exact (Complex.abs_im_le_norm _).trans (h z))
  intro z
  refine (sum_le_sum (fun i _ => Complex.norm_le_abs_re_add_abs_im (f i (z i)))).trans ?_
  rw [sum_add_distrib]
  linarith only [hr z, hi z]


variable {K G : Type} [Zero K] [DecidableEq K] [Fintype K] [AddGroup G] [Fintype G] {n : ℕ}
omit [Zero K] [DecidableEq K] in
theorem fourierRowSup (χ : K → G → ℂ) (hi : Function.Injective χ)
    (ha : ∀ k x y, χ k (x+y) = χ k x * χ k y)
    (hn : ∀ k x, ‖χ k x‖ = 1) (b : K → ℂ) (k : K) (M : ℝ) (hM : ∀ x, ‖∑ l, b l * χ l x‖ ≤ M) :
    ‖b k‖ ≤ M := by
  have h (k : K) : ∑ x, (∑ l, b l * χ l x) * conj (χ k x) =
      (Fintype.card G : ℂ) * b k := by
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm, sum_eq_single_of_mem k (mem_univ _)]
    · simp [Complex.mul_conj', hn, nsmul_eq_mul]
    intro l _ hl
    rw [← mul_sum, characterZero (fun x => χ l x * conj (χ k x)) _ _, mul_zero]
    · intro x y
      simp only [ha, map_mul]
      ring
    · intro h1
      apply hl
      apply hi
      funext x
      have hx := congrFun h1 x
      change χ l x * conj (χ k x) = 1 at hx
      have hk : χ k x * conj (χ k x) = 1 := by simp [Complex.mul_conj', hn]
      exact mul_right_cancel₀ (by intro h0; rw [h0, mul_zero] at hk; exact zero_ne_one hk)
        (hx.trans hk.symm)
  have hq : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  apply (mul_le_mul_iff_left₀ hq).mp
  calc
    _ = ‖∑ x, (∑ l, b l * χ l x) * conj (χ k x)‖ := by
      rw [h, norm_mul, Complex.norm_natCast, mul_comm]
    _ ≤ ∑ x, ‖∑ l, b l * χ l x‖ := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_conj, hn, mul_one, le_refl]
    _ ≤ ∑ _ : G, M := sum_le_sum (fun x _ => hM x)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem baseFourierImproved (χ : K → G → ℂ) (hi : Function.Injective χ) (h0 : χ 0 = 1)
    (ha : ∀ k x y, χ k (x+y) = χ k x * χ k y) (hn : ∀ k x, ‖χ k x‖ = 1)
    (a : (Fin n → K) → ℂ)
    (hs : ∀ p, a p ≠ 0 → (univ.filter fun j => p j ≠ 0).card ≤ 1)
    (M : ℝ) (h : ∀ z : Fin n → G, ‖∑ p, a p * ∏ j, χ (p j) (z j)‖ ≤ M) :
    ∑ p, ‖a p‖ ≤ (1 + 4 * ((Fintype.card K : ℝ)-1)) * M := by
  let b := fun (i : Fin n) (k : K) => if k = 0 then 0 else a (Pi.single i k)
  let f := fun (i : Fin n) (x : G) => ∑ k, b i k * χ k x
  have hz (i : Fin n) : ∑ x, f i x = 0 := by
    unfold f
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    by_cases hk : k = 0
    · simp [b, hk]
    rw [← mul_sum, characterZero _ (ha k) (by rw [← h0]; exact hi.ne hk), mul_zero]
  have hb (z : Fin n → G) : ‖a 0 + ∑ i, f i (z i)‖ ≤ M := by
    have he : (∑ p, a p * ∏ j, χ (p j) (z j)) = a 0 + ∑ i, f i (z i) := by
      rw [layerOneSum _ (fun p hp => hs p (left_ne_zero_of_mul hp))]
      simp only [Pi.zero_apply, h0, Pi.one_apply, prod_const_one, mul_one]
      congr 1
      apply sum_congr rfl
      intro i _
      unfold f
      apply sum_congr rfl
      intro k _
      rw [prod_eq_single_of_mem i (mem_univ _), Pi.single_eq_same]
      · simp [b, ite_mul]
      · intro j _ hji
        rw [Pi.single_eq_of_ne hji, h0, Pi.one_apply]
    rw [← he]
    exact h z
  have hc := (baseComplex (a 0) f M hz hb).1
  have hmax (i : Fin n) : ∃ x : G, ∀ y, ‖f i y‖ ≤ ‖f i x‖ := by
    obtain ⟨x, _, hx⟩ := exists_max_image univ (fun y => ‖f i y‖) univ_nonempty
    exact ⟨x, fun y => hx y (mem_univ _)⟩
  choose z hmax using hmax
  have hf := baseRangeComplex (a 0) f M hz hb z
  have he : ∑ p, ‖a p‖ = ‖a 0‖ + ∑ i, ∑ k, ‖b i k‖ := by
    rw [layerOneSum _ (fun p hp => hs p (by intro hp'; simp [hp'] at hp))]
    simp [b, apply_ite norm]
  have hkc : 1 ≤ Fintype.card K := Fintype.card_pos
  have hrow (i : Fin n) : ∑ k, ‖b i k‖ ≤ ((Fintype.card K : ℝ)-1) * ‖f i (z i)‖ := by
    rw [← sum_erase_add _ _ (mem_univ (0:K)), show b i 0 = 0 by simp [b], norm_zero, add_zero]
    calc
      _ ≤ ∑ _k ∈ (univ.erase (0:K)), ‖f i (z i)‖ := by
        apply sum_le_sum
        intro k _
        exact fourierRowSup χ hi ha hn (b i) k _ (hmax i)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub hkc]
        norm_num
  rw [he]
  calc
    _ ≤ M + ∑ i, ((Fintype.card K : ℝ)-1) * ‖f i (z i)‖ :=
      add_le_add hc (sum_le_sum (fun i _ => hrow i))
    _ = M + ((Fintype.card K : ℝ)-1) * (∑ i, ‖f i (z i)‖) := by rw [mul_sum]
    _ ≤ M + ((Fintype.card K : ℝ)-1) * (4*M) := by
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr (by exact_mod_cast hkc))
    _ = _ := by ring

end CyclicBH

namespace CyclicBH
/-- The actual degree-one optimal uniform BH constant: an improvement
of (4.13) obtained by bounding real and imaginary ranges separately. -/
theorem optimalDegreeOne (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    optimalUniformBH q 1 ≤ 1 + 4*((q:ℝ)-1) := by
  have hm : 1+4*((q:ℝ)-1) ∈ admissibleUniformBH q 1 := by
    have hq0 : (2:ℝ) ≤ q := by exact_mod_cast hq
    refine ⟨by linarith, ?_⟩
    intro n a hs M _ h
    norm_num
    simpa [ZMod.card] using baseFourierImproved (cyc q) (cyc_inj q) (cyc_zero q) (cyc_add q) (cyc_norm q)
      a (by simpa [supp] using hs) M h
  exact csInf_le ⟨1, fun _ hb => admissibleUniformBH_ge_one q (by decide) hb⟩ hm

theorem optimalDegreeOne_article (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    optimalUniformBH q 1 ≤ 1+2*Real.pi*((q:ℝ)-1) := by
  refine (optimalDegreeOne q hq).trans ?_
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp := Real.pi_gt_three
  nlinarith only [mul_nonneg (show 0 ≤ 2*Real.pi-4 by linarith) (show 0 ≤ (q:ℝ)-1 by linarith)]
end CyclicBH
