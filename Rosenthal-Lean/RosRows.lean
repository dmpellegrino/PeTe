import RosMain
open scoped ENNReal
open RosComplex RosNorm Finset
namespace RosRows
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {n N : ℕ} {w D : ℝ}

theorem row_identity (T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (x : Fin n → ℝ) (j : Fin N) :
    T x j = ∑ i, x i * T (Pi.single i 1) j := by
  have he : x = ∑ i, x i • (Pi.single i 1 : Fin n → ℝ) := by
    ext a
    simp [sum_apply, Pi.single_apply]
  conv => lhs; rw [he]
  simp [map_sum, sum_apply]

theorem column_bound (hp : 2 < p.toReal) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hD : 0 ≤ D) (T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (hT : ∀ x, lp p (T x) ≤ D * ros p w x) (i : Fin n) :
    (∑ j, |T (Pi.single i 1) j|^p.toReal) ≤ D^p.toReal := by
  have hp0 : 0 < p.toReal := by linarith
  let x : Fin n → ℝ := Pi.single i 1
  have h := Real.rpow_le_rpow (show 0 ≤ lp p (T x) from norm_nonneg _) (hT x) hp0.le
  have hr : 0 ≤ ros p w x := le_max_of_le_left (norm_nonneg _)
  rw [lp_pow hp0, Real.mul_rpow hD hr, ros_pow hp0 hw] at h
  have h1 : (∑ k, |x k|^p.toReal) = 1 := by
    rw [sum_eq_single i]
    · simp [x]
    · intro j _ hji
      simp [x, Pi.single_eq_of_ne hji, Real.zero_rpow hp0.ne']
    · simp
  have h2 : (∑ k, x k ^2) = 1 := by
    rw [sum_eq_single i]
    · simp [x]
    · intro j _ hji
      simp [x, Pi.single_eq_of_ne hji]
    · simp
  have hw1 : w^p.toReal ≤ 1 := by
    simpa using Real.rpow_le_rpow hw hw' hp0.le
  rw [h1, h2, Real.one_rpow, mul_one, max_eq_left hw1, mul_one] at h
  exact h

private theorem scalar {A B c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (h : B^2 ≤ c * max A (t * B)) :
    B ≤ Real.sqrt (c*A) + c*t := by
  rcases le_total (t*B) A with h'|h'
  · rw [max_eq_left h'] at h
    exact (Real.le_sqrt_of_sq_le h).trans (le_add_of_nonneg_right (mul_nonneg hc ht))
  · rw [max_eq_right h', ← mul_assoc, sq] at h
    rcases le_or_gt B 0 with hB|hB
    · exact hB.trans (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hc ht))
    · exact (le_of_mul_le_mul_right h hB).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))

theorem row_bound (hp : 2 < p.toReal) (hw : 0 ≤ w) (hD : 0 ≤ D)
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (hT : ∀ x, lp p (T x) ≤ D * ros p w x)
    (j : Fin N) :
    (∑ i, T (Pi.single i 1) j ^ 2)^(p.toReal/2) ≤
      Real.sqrt (D^p.toReal * ∑ i, |T (Pi.single i 1) j|^p.toReal) +
      D^p.toReal * w^p.toReal := by
  have hp0 : 0 < p.toReal := by linarith
  let y : Fin n → ℝ := fun i => T (Pi.single i 1) j
  have hs : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hy : T y j = ∑ i, y i ^ 2 := by
    rw [row_identity T y j]
    simp only [y, sq]
  have he : |T y j|^p.toReal ≤ ∑ k, |T y k|^p.toReal :=
    single_le_sum (f := fun k => |T y k|^p.toReal)
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (mem_univ j)
  rw [hy, abs_of_nonneg hs, ← lp_pow hp0] at he
  have h := he.trans (Real.rpow_le_rpow (norm_nonneg _) (hT y) hp0.le)
  have hr : 0 ≤ ros p w y := le_max_of_le_left (norm_nonneg _)
  rw [Real.mul_rpow hD hr, ros_pow hp0 hw] at h
  apply scalar (Real.rpow_nonneg hD _) (Real.rpow_nonneg hw _)
  rw [← Real.rpow_mul_natCast hs, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact h

private theorem aggregate {c : ℝ} (hc : 0 ≤ c) (A : Fin N → ℝ)
    (hA : ∀ j, 0 ≤ A j) (hs : ∑ j, A j ≤ (n:ℝ)*c) :
    ∑ j, Real.sqrt (c*A j) ≤ c * Real.sqrt ((N:ℝ) * n) := by
  simp_rw [Real.sqrt_mul hc]
  have h := Real.sum_sqrt_mul_sqrt_le (f := fun _ : Fin N => c) univ (fun _ => hc) hA
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine (h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _))).trans ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_mul (Nat.cast_nonneg n),
    Real.sqrt_mul (Nat.cast_nonneg N)]
  have hsq := congrArg (fun x => x * (Real.sqrt (N:ℝ) * Real.sqrt (n:ℝ))) (Real.sq_sqrt hc)
  dsimp only at hsq
  linarith only [hsq]

theorem rows (hp : 2 < p.toReal) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hD : 0 ≤ D) (T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (hT : ∀ x, lp p (T x) ≤ D * ros p w x) :
    (∑ j, (∑ i, T (Pi.single i 1) j ^ 2)^(p.toReal/2)) ≤
      D^p.toReal * (Real.sqrt ((N:ℝ) * n) + N * w^p.toReal) := by
  let A := fun j => ∑ i, |T (Pi.single i 1) j|^p.toReal
  have hA (j : Fin N) : 0 ≤ A j := sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hs : ∑ j, A j ≤ (n:ℝ)*D^p.toReal := by
    unfold A
    rw [sum_comm]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun i _ => column_bound hp hw hw' hD T hT i)
  refine (sum_le_sum (s := univ) fun j _ => row_bound hp hw hD T hT j).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add,
    mul_left_comm (N:ℝ)]
  exact add_le_add (aggregate (Real.rpow_nonneg hD _) A hA hs) le_rfl

#print axioms rows
end RosRows
