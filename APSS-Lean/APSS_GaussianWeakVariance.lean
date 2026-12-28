import APSS_GaussianBandAssembly

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- A finite power-unit ball for 0 < p ≤ 2 lies in the Euclidean unit ball. -/
theorem powerBall_sum_sq_le_one {n : ℕ} {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (x : Fin n → ℝ) (hx : ∑ j, |x j|^p ≤ 1) :
    ∑ j, (x j)^2 ≤ 1 := by
  refine (Finset.sum_le_sum (fun j _ => ?_)).trans hx
  have hj := matrixTest_abs_le_one hp (⟨x,hx⟩ : MatrixTestBall n p) j
  have H := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j)) hj hp.le hp2
  rwa [Real.rpow_two,sq_abs] at H

/-- The concrete weak-variance bound using Hölder on each column. The
hypotheses are power-unit balls and the squared column norm bound alone. -/
theorem matrix_weak_variance {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {p a b K : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) (hab : a.HolderConjugate b)
    (hK : 0 ≤ K)
    (hB : ∀ j, (∑ i, |B i j|^(2*a))^(1/a) ≤ K)
    (x : Fin n → ℝ) (y : Fin m → ℝ)
    (hx : ∑ j, |x j|^p ≤ 1) (hy : ∑ i, |y i|^(2*b) ≤ 1) :
    (∑ i, ∑ j, (B i j)^2 * (x j)^2 * (y i)^2) ≤ K := by
  have hsq (z c : ℝ) : |z^2|^c = |z|^(2*c) := by
    rw [abs_pow,← Real.rpow_two,← Real.rpow_mul (abs_nonneg _)]
  have hby : (∑ i, |y i|^(2*b))^(1/b) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow
      (by positivity : 0 ≤ ∑ i, |y i|^(2*b)) hy (div_nonneg zero_le_one hab.right_pos.le)
  have hcol (j : Fin n) : ∑ i, (B i j)^2 * (y i)^2 ≤ K := by
    have H := Real.inner_le_Lp_mul_Lq Finset.univ (fun i => (B i j)^2) (fun i => (y i)^2) hab
    simp only [hsq] at H
    exact H.trans ((mul_le_of_le_one_right (by positivity) hby).trans (hB j))
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (x j)^2 * ∑ i, (B i j)^2 * (y i)^2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ j, (x j)^2 * K := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg _)
    _ = (∑ j, (x j)^2)*K := by rw [Finset.sum_mul]
    _ ≤ K := mul_le_of_le_one_left hK (powerBall_sum_sq_le_one hp hp2 x hx)

/-- The exact exponents of (weakvar) in the manuscript. -/
theorem matrix_weak_variance_manuscript {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {p q L : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) (hL : 0 < L)
    (hB : ∀ j, (∑ i, |B i j|^(2*q/(2-q)))^(1/(2*q/(2-q))) ≤ Real.sqrt (1/L))
    (x : Fin n → ℝ) (y : Fin m → ℝ)
    (hx : ∑ j, |x j|^p ≤ 1) (hy : ∑ i, |y i|^(q/(q-1)) ≤ 1) :
    (∑ i, ∑ j, (B i j)^2 * (x j)^2 * (y i)^2) ≤ 1/L := by
  let a := q/(2-q)
  let b := (q/(q-1))/2
  have hq : 1 < q := hp.trans_le hpq
  have hq0 : 0 < q := by linarith
  have h2q : 0 < 2-q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have ha : 1 < a := by dsimp [a]; exact (lt_div_iff₀ h2q).mpr (by linarith)
  have hab : a.HolderConjugate b := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨ha,?_⟩
    dsimp [a,b]
    field_simp
    ring
  have ha2 : 2*a = 2*q/(2-q) := by dsimp [a]; ring
  have hb2 : 2*b = q/(q-1) := by dsimp [b]; ring
  have hB' (j : Fin n) : (∑ i, |B i j|^(2*a))^(1/a) ≤ 1/L := by
    have H := hB j
    rw [← ha2] at H
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (∑ i, |B i j|^(2*a))^(1/(2*a))) H 2
    rw [Real.sq_sqrt (by positivity)] at h
    rwa [← Real.rpow_two,← Real.rpow_mul (by positivity),
      show 1/(2*a)*2 = 1/a by field_simp] at h
  rw [← hb2] at hy
  exact matrix_weak_variance B (by linarith) (hpq.trans hq2.le) hab (by positivity) hB' x y hx hy

#print axioms powerBall_sum_sq_le_one
#print axioms matrix_weak_variance
#print axioms matrix_weak_variance_manuscript
end
end APSS
