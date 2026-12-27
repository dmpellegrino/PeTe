import LPChunks.HeightConstraints
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs

namespace PTHeight

/-- The alphabet is fixed before the coefficients, and includes zero only once. -/
theorem column_alphabet (u : ℝ) (hu : 0 < u) :
    ∃ Q : Finset ℝ, (Q.card:ℝ) ≤ 1+2/u^4 ∧
      ∀ x : ℝ, |x| ≤ 1/u → ∃ y ∈ Q, |y| ≤ |x| ∧ |x-y| ≤ u^3 := by
  classical
  let n : ℤ := ⌊1/u^4⌋
  have hn : 0 ≤ n := Int.floor_nonneg.mpr (by positivity)
  let S := Finset.Icc (-n) n
  let f : ℤ → ℝ := fun k => (k:ℝ)*u^3
  refine ⟨S.image f,?_,?_⟩
  · have hc : (S.card:ℤ) = n+1-(-n) := Int.card_Icc_of_le (-n) n (by omega)
    have hc' : (S.card:ℝ) = (n:ℝ)+1-(-(n:ℝ)) := by exact_mod_cast hc
    have hh : (n:ℝ) ≤ 1/u^4 := Int.floor_le _
    apply le_trans (Nat.cast_le.mpr (Finset.card_image_le (s := S) (f := f)))
    rw [hc']
    rw [show 2/u^4 = 2*(1/u^4) by ring]
    linarith
  intro x hx
  let k : ℤ := ⌊|x|/u^3⌋
  have hk : 0 ≤ k := Int.floor_nonneg.mpr (by positivity)
  have hkn : k ≤ n := by
    apply Int.floor_mono
    exact (div_le_div_of_nonneg_right hx (by positivity : 0 ≤ u^3)).trans_eq (by field_simp; ring)
  have hl : (k:ℝ)*u^3 ≤ |x| := (le_div_iff₀ (by positivity : 0 < u^3)).mp (Int.floor_le _)
  have hh : |x| < ((k:ℝ)+1)*u^3 := (div_lt_iff₀ (by positivity : 0 < u^3)).mp
    (Int.lt_floor_add_one _)
  have hk0 : 0 ≤ (k:ℝ)*u^3 := by positivity
  by_cases h : 0 ≤ x
  · refine ⟨f k,Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨by omega,hkn⟩,rfl⟩,?_,?_⟩
    · exact (abs_of_nonneg hk0).le.trans hl
    · unfold f
      rw [abs_of_nonneg h] at hl hh
      rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      linarith
  · refine ⟨f (-k),Finset.mem_image.mpr ⟨-k,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩,?_,?_⟩
    · simp only [f,Int.cast_neg,neg_mul,abs_neg,abs_of_nonneg hk0]
      exact hl
    · simp only [f,Int.cast_neg,neg_mul]
      rw [abs_of_neg (lt_of_not_ge h)] at hl hh
      rw [abs_of_nonpos (by linarith : x - -((k:ℝ)*u^3) ≤ 0)]
      linarith

#print axioms column_alphabet

/-- One choice of rounded coefficients works at every output coordinate. -/
theorem rounded_columns {M n : ℕ} (u s : ℝ) (hu : 0 < u) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (Q : Finset ℝ) (hQ : ∀ x : ℝ, |x| ≤ 1/u → ∃ y ∈ Q, |y| ≤ |x| ∧ |x-y| ≤ u^3)
    (B : Fin M → Fin M → ℝ) (hB : ∀ i j, |B i j| ≤ s^2)
    (i : Fin n → Fin M) (c : Fin n → ℝ) (hn : (n:ℝ) ≤ s^2/u^2)
    (hc : (∑ k, |c k|) ≤ 1/u) :
    ∃ d : Fin n → ℝ, (∀ k, d k ∈ Q) ∧
      ∀ (j : Fin M) (x : ℝ), |x-(∑ k, c k*B j (i k))| ≤ 5*u/2 →
        |x-(∑ k, d k*(if u^2 ≤ |B j (i k)| then B j (i k) else 0))| ≤ 5*u := by
  have hsingle (k) : |c k| ≤ 1/u :=
    (Finset.single_le_sum (f := fun t => |c t|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)).trans hc
  choose d hd using fun k => hQ _ (hsingle k)
  refine ⟨d,fun k => (hd k).1,?_⟩
  intro j x hx
  let b := fun k => B j (i k)
  let t := fun k => if u^2 ≤ |b k| then b k else 0
  have hr := rounding_error_bound c d b u s hu hs hs1 (fun k => (hd k).2.2)
    (fun k => hB j (i k)) (by simpa using hn)
  have ht (k) : |b k-t k| ≤ u^2 := by
    unfold t
    split_ifs with h
    · simpa using sq_nonneg u
    · simpa using (le_of_not_ge h)
  have hz := truncation_error_bound d (fun k => b k-t k) u hu ht
    ((Finset.sum_le_sum (fun k _ => (hd k).2.1)).trans hc)
  have h := stage_error_bound _ _ _ _ hu.le hx hr hz
  change |x - (∑ k, d k*t k)| ≤ _
  change |x - (∑ k, c k*b k) + (∑ k, (c k-d k)*b k) + (∑ k, d k*(b k-t k))| ≤ _ at h
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib] at h
  convert h using 2
  ring

#print axioms rounded_columns
end PTHeight

