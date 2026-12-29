/- The coefficient comparison (2.3), for finite support-grouped arrays.
   The Hilbert–Schmidt norm equals the Euclidean norm of coefficients
   by the separate orthonormality result; this file proves the scalar step. -/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
open scoped BigOperators
noncomputable section
namespace QuditExponentCoefficient

theorem local_compare {A : Type*} [Fintype A] (d q : ℕ) (hd : 0 < d) (hq : 0 < q)
    (hcard : Fintype.card A = q^d) (b : A → ℝ) (hb : ∀ a, 0 ≤ b a) :
    (∑ a, b a ^ (2*(d:ℝ)/((d:ℝ)+1))) ≤
      (Real.sqrt (q:ℝ) * Real.sqrt (∑ a, b a ^ 2)) ^ (2*(d:ℝ)/((d:ℝ)+1)) := by
  classical
  let p : ℝ := 2*(d:ℝ)/((d:ℝ)+1)
  let r : ℝ := ((d:ℝ)+1)/(d:ℝ)
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hp : 0 < p := by dsimp [p]; positivity
  have hr : 1 ≤ r := by dsimp [r]; apply (le_div_iff₀ hdR).2; linarith
  have hpr : p*r = 2 := by dsimp [p,r]; field_simp
  have H := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (f := fun a => b a ^ p) hr (fun a _ => Real.rpow_nonneg (hb a) _)
  simp only [Finset.card_univ,hcard,Nat.cast_pow] at H
  have hqpow : ((q:ℝ)^d)^(r-1) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqR.le]
    have he : (d:ℝ)*(r-1)=1 := by dsimp [r]; field_simp
    rw [he,Real.rpow_one]
  have hp2 : ∀ a, (b a ^ p)^r = b a^2 := by
    intro a
    rw [← Real.rpow_mul (hb a), hpr]
    exact Real.rpow_natCast _ 2
  simp_rw [hqpow,hp2] at H
  have hs : 0 ≤ ∑ a, b a^2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hu : 0 ≤ ∑ a, b a^p := Finset.sum_nonneg (fun a _ => Real.rpow_nonneg (hb a) _)
  have hsq : (Real.sqrt (q:ℝ) * Real.sqrt (∑ a, b a^2))^2 =
      (q:ℝ)*(∑ a,b a^2) := by rw [mul_pow, Real.sq_sqrt hqR.le, Real.sq_sqrt hs]
  change _ ≤ _ at H
  rw [← hsq] at H
  have hn : 0 ≤ Real.sqrt (q:ℝ) * Real.sqrt (∑ a, b a^2) := by positivity
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg hu r) H (by positivity : 0 ≤ 1/r)
  rw [← Real.rpow_mul hu, ← Real.rpow_natCast, ← Real.rpow_mul hn] at H'
  have hr1 : r * (1/r) = 1 := by
    have hr0 : 0 < r := by linarith
    field_simp [hr0.ne']
  have hr2 : (2:ℝ)*(1/r) = p := by dsimp [p,r]; field_simp
  norm_num only [Nat.cast_ofNat] at H'
  rw [hr1,hr2,Real.rpow_one] at H'
  exact H'

theorem coefficient_compare {I A : Type*} [Fintype I] [Fintype A]
    (d q : ℕ) (hd : 0 < d) (hq : 0 < q) (hcard : Fintype.card A = q^d)
    (b : I → A → ℝ) (hb : ∀ i a, 0 ≤ b i a) :
    (∑ i, ∑ a, b i a ^ (2*(d:ℝ)/((d:ℝ)+1))) ^ (((d:ℝ)+1)/(2*(d:ℝ))) ≤
      Real.sqrt (q:ℝ) * (∑ i, (Real.sqrt (∑ a, b i a^2)) ^ (2*(d:ℝ)/((d:ℝ)+1))) ^
        (((d:ℝ)+1)/(2*(d:ℝ))) := by
  let p : ℝ := 2*(d:ℝ)/((d:ℝ)+1)
  let t : ℝ := ((d:ℝ)+1)/(2*(d:ℝ))
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht : 0 < t := by dsimp [t]; positivity
  have hpt : p*t = 1 := by dsimp [p,t]; field_simp
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => local_compare d q hd hq hcard (b i) (hb i))
  change (∑ i, ∑ a, b i a ^ p) ≤ ∑ i, (Real.sqrt (q:ℝ) * Real.sqrt (∑ a,b i a^2))^p at H
  have hn : 0 ≤ ∑ i, ∑ a, b i a^p := by
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ => Real.rpow_nonneg (hb i a) _))
  have H' := Real.rpow_le_rpow hn H ht.le
  change _ ≤ _ at H'
  simp_rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ← Finset.mul_sum] at H'
  rw [Real.mul_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)),
    ← Real.rpow_mul (Real.sqrt_nonneg _), hpt, Real.rpow_one] at H'
  exact H'

end QuditExponentCoefficient
#print axioms QuditExponentCoefficient.local_compare
#print axioms QuditExponentCoefficient.coefficient_compare
