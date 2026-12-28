import APSS_TheoremACrossRegime

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

/-- A positive extremizer of the squared matrix yields the exact column
weights in the crossing regime, for matrices without zero rows/columns. -/
theorem cross_optimal_weights {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (A : Fin m → Fin n → ℝ) {a b s t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 2 < t) (hst : s < t)
    (hα : a*s+s/2=1) (hβ : 2*b+2/t=1)
    (hrow : ∀ i, ∃ j, A i j ≠ 0) (hcol : ∀ j, ∃ i, A i j ≠ 0) :
    ∃ ν : Fin n → ℝ, (∀ j, 0 < ν j) ∧ (∑ j, ν j = 1) ∧
      (∑ i, (∑ j, (A i j)^2*(ν j)^(-2*a))^(1/(2*b)))^b = matrixDualSup s t A := by
  let B : Fin n → Fin m → ℝ := fun j i => (A i j)^2
  have hB (j : Fin n) (i : Fin m) : 0 ≤ B j i := sq_nonneg _
  obtain ⟨x,hx,hxn,hmax⟩ := positive_power_sphere_max B (t/2) (s/2) (by linarith) (by positivity)
  let M := ∑ j, (∑ i, B j i*x i)^(s/2)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hB j i) (hx i)) _
  have hbound := positive_power_bound_of_unit B (t/2) (s/2) M (by linarith) (by positivity) hB hmax
  let y : Fin m → ℝ := fun i => Real.sqrt (x i)
  have hy : ∑ i, |y i|^t = 1 := by
    simp_rw [y,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul (hx _),
      show (1/2:ℝ)*t=t/2 by ring]
    exact hxn
  let Y : MatrixTestBall m t := ⟨y,hy.le⟩
  have hMy : M = (matrixDualTest s A y)^s := by
    rw [dualTest_power_eq A y hs]
    dsimp [M,B]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, Real.sq_sqrt (hx i)]
    ring
  have hMD : M ≤ (matrixDualSup s t A)^s := by
    rw [hMy]
    exact Real.rpow_le_rpow (matrixDualTest_nonneg s A y)
      (le_csSup (matrixDualSup_bdd hs (by linarith) A) ⟨Y,rfl⟩) hs.le
  have hD : 0 ≤ matrixDualSup s t A := matrixDualSup_nonneg hs (by linarith) A
  have hDM : matrixDualSup s t A ≤ M^(1/s) := by
    apply dualSup_upper_of_test_power A hs (by linarith) (Real.rpow_nonneg hM _)
    intro z
    have H := hbound (fun i => z.val i^2) (fun i => sq_nonneg _)
    have Hsum : ∑ i,(z.val i^2)^(t/2) ≤ 1 := by
      simp_rw [← sq_abs (z.val _),← Real.rpow_two (|z.val _|),← Real.rpow_mul (abs_nonneg _),
        show (2:ℝ)*(t/2)=t by ring]
      exact z.property
    have hL : ∑ j, (∑ i, B j i*z.val i^2)^(s/2) = (matrixDualTest s A z.val)^s := by
      rw [dualTest_power_eq _ _ hs]
      dsimp [B]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hL,show s/2/(t/2)=s/t by ring] at H
    rw [← Real.rpow_mul hM,one_div_mul_cancel hs.ne',Real.rpow_one]
    exact H.trans (mul_le_of_le_one_right hM (by
      simpa using Real.rpow_le_rpow (by positivity : 0 ≤ ∑ i, (z.val i^2)^(t/2)) Hsum (by linarith [div_pos hs (show 0<t by linarith)] : 0 ≤ s/t)))
  have hM_eq : M = (matrixDualSup s t A)^s := le_antisymm hMD (by
    have HH := Real.rpow_le_rpow hD hDM hs.le
    rwa [← Real.rpow_mul hM,one_div_mul_cancel hs.ne',Real.rpow_one] at HH)
  have hxp : ∃ i, 0 < x i := by
    by_contra! H
    have hxz (i : Fin m) : x i=0 := le_antisymm (H i) (hx i)
    simp [hxz,Real.zero_rpow (by linarith : t/2 ≠ 0)] at hxn
  obtain ⟨i,hi⟩ := hxp
  obtain ⟨j,hj⟩ := hrow i
  have hpos : 0 < ∑ k, B j k*x k :=
    (mul_pos (sq_pos_of_ne_zero hj) hi).trans_le (Finset.single_le_sum
      (fun k _ => mul_nonneg (hB j k) (hx k)) (Finset.mem_univ i))
  have hMpos : 0 < M := (Real.rpow_pos_of_pos hpos _).trans_le
    (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hB j i) (hx i)) _) (Finset.mem_univ j))
  have hDpos : 0 < matrixDualSup s t A := by
    by_contra! H
    have H' := le_antisymm H hD
    rw [hM_eq,H',Real.zero_rpow hs.ne'] at hMpos
    exact (lt_irrefl _ hMpos)
  let D := matrixDualSup s t A
  let C : Fin n → Fin m → ℝ := fun j i => B j i/D^2
  have hC (j : Fin n) (i : Fin m) : 0 ≤ C j i := div_nonneg (hB j i) (sq_nonneg _)
  have he (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
      (∑ j, (∑ i, C j i*w i)^(s/2)) = (∑ j, (∑ i, B j i*w i)^(s/2))/M := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    have he' : ∑ i, C j i*w i = (∑ i, B j i*w i)/D^2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [C]
      ring
    rw [he',Real.div_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (hB j i) (hw i)) (sq_nonneg _),
      ← Real.rpow_two D,← Real.rpow_mul hD,show (2:ℝ)*(s/2)=s by ring,← hM_eq]
  have hnorm : ∑ j, (∑ i, C j i*x i)^(s/2)=1 := by
    rw [he x hx]
    exact div_self hMpos.ne'
  have hcb (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
      (∑ j, (∑ i, C j i*w i)^(s/2)) ≤ (∑ i, w i^(t/2))^(s/2/(t/2)) := by
    rw [he w hw,div_le_iff₀ hMpos,mul_comm]
    exact hbound w hw
  have hx' := normalized_optimizer_positive C x (t/2) (s/2) (by linarith) (by positivity)
    (by linarith) hC (fun i => by
      obtain ⟨j,hj⟩ := hrow i
      exact ⟨j,div_pos (sq_pos_of_ne_zero hj) (sq_pos_of_pos hDpos)⟩) hx hxn hnorm hcb
  let w : Fin n → ℝ := fun j => ∑ i, C j i*x i
  have hw (j : Fin n) : 0 < w j := by
    obtain ⟨i,hi⟩ := hcol j
    exact (mul_pos (div_pos (sq_pos_of_ne_zero hi) (sq_pos_of_pos hDpos)) (hx' i)).trans_le
      (Finset.single_le_sum (fun i _ => mul_nonneg (hC j i) (hx i)) (Finset.mem_univ i))
  have stat := positive_stationarity C x w (t/2) (s/2) (by linarith) (by positivity) hx' hw hxn hnorm (fun _ => rfl) hcb
  refine ⟨fun j => (w j)^(s/2), fun j => Real.rpow_pos_of_pos (hw j) _, hnorm, ?_⟩
  have H (i : Fin m) :
      ∑ j, (A i j)^2*((w j)^(s/2))^(-2*a) = D^2*(x i)^(t/2-1) := by
    simp_rw [← Real.rpow_mul (hw _).le,show s/2*(-2*a)=s/2-1 by nlinarith]
    have HH := congrArg (fun z : ℝ => D^2*z) (stat i)
    rw [Finset.mul_sum] at HH
    refine Eq.trans ?_ HH
    apply Finset.sum_congr rfl
    intro j _
    dsimp [C,B]
    have hDn : D ≠ 0 := hDpos.ne'
    field_simp [hDn]
  have hbexp : (t/2-1)*(1/(2*b))=t/2 := by
    have H := hβ
    field_simp at H ⊢
    nlinarith
  have hpow (i : Fin m) :
      (∑ j, (A i j)^2*((w j)^(s/2))^(-2*a))^(1/(2*b)) = D^(1/b)*(x i)^(t/2) := by
    rw [H i,Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg (hx' i).le _),
      ← Real.rpow_two D,← Real.rpow_mul (show 0 ≤ D from hD),← Real.rpow_mul (hx' i).le,
      show (2:ℝ)*(1/(2*b))=1/b by field_simp,hbexp]
  change (∑ i, (∑ j,(A i j)^2*((w j)^(s/2))^(-2*a))^(1/(2*b)))^b = D
  simp_rw [hpow]
  rw [← Finset.mul_sum,hxn,mul_one,← Real.rpow_mul (show 0 ≤ D from hD),one_div_mul_cancel hb.ne',Real.rpow_one]

#print axioms cross_optimal_weights
end
end APSS
