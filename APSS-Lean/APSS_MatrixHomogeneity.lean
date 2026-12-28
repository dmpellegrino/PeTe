module
public import APSS_MatrixCenterBound
public section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace APSS

theorem power_sum_zero_vector {n : ℕ} {p : ℝ} (_hp : 0 < p)
    (x : Fin n → ℝ) (hz : ∑ j, |x j|^p = 0) : x = 0 := by
  funext j
  have H := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) =>
    Real.rpow_nonneg (abs_nonneg (x k)) p) (Finset.mem_univ j)
  rw [hz] at H
  by_contra! h
  exact (not_lt_of_ge H) (Real.rpow_pos_of_pos (abs_pos.mpr h) _)

theorem normalized_power_ball {n : ℕ} {p : ℝ} (hp : 0 < p)
    (x : Fin n → ℝ) (hz : 0 < ∑ j, |x j|^p) :
    (∑ j, |x j / (∑ k, |x k|^p)^(1/p)|^p) ≤ 1 := by
  let c := (∑ k, |x k|^p)^(1/p)
  have hc : 0 < c := Real.rpow_pos_of_pos hz _
  have hc' : c^p = ∑ k, |x k|^p := by
    dsimp [c]
    rw [← Real.rpow_mul hz.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  change (∑ j, |x j/c|^p) ≤ 1
  simp_rw [abs_div, abs_of_pos hc, Real.div_rpow (abs_nonneg _) hc.le]
  rw [← Finset.sum_div, hc', div_self hz.ne']

theorem matrixRowPower_scale {n : ℕ} (q : ℝ) (v x : Fin n → ℝ)
    (c : ℝ) (hc : 0 ≤ c) :
    matrixRowPower q v (fun j => c*x j) = c^q * matrixRowPower q v x := by
  unfold matrixRowPower
  have H : (∑ j, v j * (c * x j)) = c * ∑ j, v j*x j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [H,abs_mul,abs_of_nonneg hc,Real.mul_rpow hc (abs_nonneg _)]

theorem matrixOperator_global {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (V : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i, |∑ j, V i j*x j|^q) ≤
      (matrixOperator p q V)^q*(∑ j, |x j|^p)^(q/p) := by
  let z := ∑ j, |x j|^p
  have hz : 0 ≤ z := by dsimp [z]; positivity
  rcases eq_or_lt_of_le hz with hz0 | hz0
  · have hx : x = 0 := power_sum_zero_vector hp x hz0.symm
    rw [hx]
    simp [Real.zero_rpow hp.ne',Real.zero_rpow hq.ne',
      Real.zero_rpow (show q/p ≠ 0 by positivity)]
  let c := z^(1/p)
  have hc : 0 < c := Real.rpow_pos_of_pos hz0 _
  let b : MatrixTestBall n p := ⟨fun j => x j/c, normalized_power_ball hp x hz0⟩
  have he : x = fun j => c*b.val j := by
    funext j
    dsimp [b]
    field_simp
  have hcq : c^q = z^(q/p) := by
    dsimp [c]
    rw [← Real.rpow_mul hz, show 1/p*q=q/p by ring]
  have H := matrixTotalTest_le hp hq.le V b
  rw [← matrixOperator_pow hp hq] at H
  change matrixTotalTest q V x ≤ _
  calc
    matrixTotalTest q V x = c^q * matrixTotalTest q V b.val := by
      calc
        _ = matrixTotalTest q V (fun j => c*b.val j) := congrArg (matrixTotalTest q V) he
        _ = _ := by
          unfold matrixTotalTest
          simp_rw [matrixRowPower_scale q _ b.val c hc.le, ← Finset.mul_sum]
    _ ≤ c^q * (matrixOperator p q V)^q := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by rw [hcq,mul_comm]

theorem matrixDualTest_scale {m n : ℕ} {s : ℝ} (hs : 0 < s)
    (V : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    matrixDualTest s V (fun i => c*b i) = c * matrixDualTest s V b := by
  unfold matrixDualTest
  have he (j : Fin n) : (∑ i, (c*b i*V i j)^2) = c^2 * ∑ i, (b i*V i j)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [he, Real.mul_rpow (sq_nonneg c) (Finset.sum_nonneg fun i _ => sq_nonneg (b i*V i _)),
    ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (sq_nonneg c) _) (by positivity),
    ← Real.rpow_two c, ← Real.rpow_mul hc, ← Real.rpow_mul hc,
    show (2:ℝ)*(s/2)*(1/s)=1 by field_simp, Real.rpow_one]

theorem matrixDualSup_global {m n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (V : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    matrixDualTest s V b ≤ (∑ i, |b i|^t)^(1/t)*matrixDualSup s t V := by
  let z := ∑ i, |b i|^t
  have hz : 0 ≤ z := by dsimp [z]; positivity
  rcases eq_or_lt_of_le hz with hz0 | hz0
  · have hb : b = 0 := power_sum_zero_vector ht b hz0.symm
    rw [hb]
    simp [matrixDualTest, Real.zero_rpow ht.ne',Real.zero_rpow (show s/2 ≠ 0 by positivity),
      Real.zero_rpow (inv_ne_zero hs.ne'), Real.zero_rpow (inv_ne_zero ht.ne')]
  let c := z^(1/t)
  have hc : 0 < c := Real.rpow_pos_of_pos hz0 _
  let u : MatrixTestBall m t := ⟨fun i => b i/c, normalized_power_ball ht b hz0⟩
  have he : b = fun i => c*u.val i := by
    funext i
    dsimp [u]
    field_simp
  have H := le_csSup (matrixDualSup_bdd hs ht V) (Set.mem_range_self u)
  change matrixDualTest s V u.val ≤ matrixDualSup s t V at H
  calc
    matrixDualTest s V b = matrixDualTest s V (fun i => c*u.val i) :=
      congrArg (matrixDualTest s V) he
    _ = c*matrixDualTest s V u.val := matrixDualTest_scale hs V u.val c hc.le
    _ ≤ _ := mul_le_mul_of_nonneg_left H hc.le

#print axioms power_sum_zero_vector
#print axioms normalized_power_ball
#print axioms matrixRowPower_scale
#print axioms matrixOperator_global
#print axioms matrixDualTest_scale
#print axioms matrixDualSup_global
end APSS
