import LPChunks.PursuitMatrixBudget

open scoped BigOperators

namespace PTInterlace

noncomputable def pursuitLp {M : ℕ} (p : ℝ) (v : Fin M → ℝ) : ℝ :=
  (∑ j, |v j|^p)^(1/p)

theorem pursuit_lp_power {M : ℕ} (p : ℝ) (hp : 0 < p)
    (v : Fin M → ℝ) : pursuitLp p v ^ p = ∑ j, |v j|^p := by
  have hs : 0 ≤ ∑ j, |v j|^p :=
    Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg (v j)) _)
  unfold pursuitLp
  rw [← Real.rpow_mul hs, div_mul_cancel₀ _ hp.ne', Real.rpow_one]

theorem pursuit_lp_add {M : ℕ} (p : ℝ) (hp : 1 ≤ p)
    (v w : Fin M → ℝ) :
    pursuitLp p (v+w) ≤ pursuitLp p v+pursuitLp p w := by
  simpa only [pursuitLp, Pi.add_apply] using
    Real.Lp_add_le (Finset.univ : Finset (Fin M)) v w hp

theorem pursuit_lp_smul {M : ℕ} (p a : ℝ) (hp : 0 < p)
    (v : Fin M → ℝ) :
    pursuitLp p (a • v) = |a| *pursuitLp p v := by
  unfold pursuitLp
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
    Real.mul_rpow (abs_nonneg a) (abs_nonneg _)]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg a) _)
    (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg (v j)) _)),
    ← Real.rpow_mul (abs_nonneg a)]
  have he : p*(1/p) = 1 := by field_simp [hp.ne']
  rw [he, Real.rpow_one]

/-- Selected columns may repeat. The budget uses the l1 norm of the
actual list, not the number of distinct labels. -/
theorem pursuit_selected_column_budget {M : ℕ}
    (B : Fin M → Fin M → ℝ) (p P : ℝ) (hp : 1 ≤ p) (hP : 0 < P)
    (hcol : ∀ j, (∑ l, |B l j|^p) ≤ P^p)
    (i : ℕ → Fin M) (c : ℕ → ℝ) (n : ℕ) :
    pursuitLp p (fun l => ∑ k ∈ Finset.range n, c k*B l (i k)) ≤
      P*(∑ k ∈ Finset.range n, |c k|) := by
  have hp0 : 0 < p := by linarith
  have hc (j : Fin M) : pursuitLp p (fun l => B l j) ≤ P := by
    have h := pursuit_lp_power p hp0 (fun l => B l j)
    apply (Real.rpow_le_rpow_iff
      (Real.rpow_nonneg (Finset.sum_nonneg (fun l _ =>
        Real.rpow_nonneg (abs_nonneg (B l j)) _)) _) hP.le hp0).mp
    change (pursuitLp p (fun l => B l j))^p ≤ P^p
    rw [h]
    exact hcol j
  induction n with
  | zero =>
    simp [pursuitLp, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_pos.mpr hp0).ne']
  | succ n ih =>
    have hfun : (fun l => ∑ k ∈ Finset.range (n+1), c k*B l (i k)) =
        (fun l => ∑ k ∈ Finset.range n, c k*B l (i k)) +
          c n • (fun l => B l (i n)) := by
      funext l
      simp only [Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun, Finset.sum_range_succ, mul_add]
    refine (pursuit_lp_add p hp _ _).trans (add_le_add ih ?_)
    rw [pursuit_lp_smul p (c n) hp0]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hc (i n)) (abs_nonneg (c n))

/-- Pointwise normal error, by Hölder at the doubled exponent. -/
theorem pursuit_normal_pointwise {M : ℕ}
    (B : Fin M → Fin M → ℝ) (r P A : ℝ) (hr : 1 < r)
    (hP : 0 < P) (_hA : 0 < A)
    (hrow : ∀ i, (∑ j, |B i j|^r) ≤ P^r)
    (beta : Fin M → ℝ) (hb : pursuitDualCost (2*r) beta ≤ A) (i : Fin M) :
    |∑ j, B i j*beta j| ≤ P*A := by
  have hq : 1 < 2*r := by linarith
  have hpq : Real.HolderConjugate (2*r) ((2*r)/(2*r-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have hcol := finite_power_budget_mono (B i) r (2*r) P
    (by linarith) (by linarith) hP (hrow i)
  have hroot : (∑ j, |B i j|^(2*r))^(1/(2*r)) ≤ P := by
    have hh := Real.rpow_le_rpow
      (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg (B i j)) _))
      hcol (one_div_nonneg.mpr (by linarith : 0 ≤ 2*r))
    rw [← Real.rpow_mul hP.le, one_div, mul_inv_cancel₀ (by linarith : 2*r ≠ 0),
      Real.rpow_one] at hh
    simpa only [one_div] using hh
  have he : 1/((2*r)/(2*r-1)) = (2*r-1)/(2*r) := by
    field_simp [show 2*r ≠ 0 by linarith, show 2*r-1 ≠ 0 by linarith]
  have hh := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin M))
    (fun j => |B i j|) (fun j => |beta j|) hpq
  simp only [abs_abs, he] at hh
  have ht : |∑ j, B i j*beta j| ≤ ∑ j, |B i j| *|beta j| := by
    simpa only [abs_mul] using
      Finset.abs_sum_le_sum_abs (fun j => B i j*beta j) Finset.univ
  exact ht.trans (hh.trans (mul_le_mul hroot hb
    (Real.rpow_nonneg (Finset.sum_nonneg (fun j _ =>
      Real.rpow_nonneg (abs_nonneg (beta j)) _)) _) hP.le))

#print axioms pursuit_lp_power
#print axioms pursuit_lp_add
#print axioms pursuit_lp_smul
#print axioms pursuit_selected_column_budget
#print axioms pursuit_normal_pointwise

end PTInterlace

