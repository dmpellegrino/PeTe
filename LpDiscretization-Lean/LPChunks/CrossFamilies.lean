import LPChunks.Main17
import LPChunks.Main18

open scoped BigOperators

namespace PTInterlace

/-! Restrict only the output indices of the normal equation.
The matrix input and all column budgets still use the full set of rows.
These estimates are conditional on the concrete column budget, whose
construction remains part of BalanceIntegration.
-/

theorem retained_power_budget {M : ℕ} (I : Finset (Fin M))
    (theta z : Fin M → ℝ) (p X : ℝ) (hp : 0 < p) (hX : 0 < X)
    (hretained : ∀ i ∈ I, (1/2 : ℝ) ≤ theta i)
    (hz : (∑ i, |theta i*z i|^p) ≤ X^p) :
    (∑ i, |if i ∈ I then z i else 0|^p) ≤ (2*X)^p := by
  classical
  have hpoint : ∀ i, |if i ∈ I then z i else 0|^p ≤
      (2 : ℝ)^p*|theta i*z i|^p := by
    intro i
    by_cases hi : i ∈ I
    · have ht : 0 ≤ theta i := by linarith [hretained i hi]
      have he : |z i| ≤ 2*|theta i*z i| := by
        rw [abs_mul, abs_of_nonneg ht]
        have hmul := mul_le_mul_of_nonneg_right (hretained i hi) (abs_nonneg (z i))
        linarith only [hmul]
      have h := Real.rpow_le_rpow (abs_nonneg (z i)) he hp.le
      simpa only [if_pos hi, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
        (abs_nonneg (theta i*z i))] using h
    · simp only [if_neg hi, abs_zero, Real.zero_rpow (ne_of_gt hp)]
      positivity
  calc
    _ ≤ ∑ i, (2 : ℝ)^p*|theta i*z i|^p :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = (2 : ℝ)^p*(∑ i, |theta i*z i|^p) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ)^p*X^p := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = (2*X)^p := (Real.mul_rpow (by norm_num) hX.le).symm

theorem normal_matrix_retained_budgets {M : ℕ} (I : Finset (Fin M))
    (Q R B : ℝ) (lam : Fin M → ℝ) (z : Fin M → Fin M → ℝ)
    (hQ : 2 ≤ Q) (hR : 0 < R) (hB : 1 ≤ B)
    (hlam : ∀ i, 0 ≤ lam i) (hcap : ∀ i, lam i*R^Q ≤ 1)
    (hfeas : ∀ i, (∑ j, |z i j|^Q) ≤ R^Q)
    (hcol : ∀ j, (∑ i, lam i*|z i j|^Q) ≤ B) :
    let E := fun i j => if i ∈ I then lam i*(|z i j|^(Q-2)*z i j) else 0
    (∀ i, (∑ j, |E i j|^(Q/(Q-1))) ≤ (B/R)^(Q/(Q-1))) ∧
    (∀ j, (∑ i, |E i j|^(Q/(Q-1))) ≤ (B/R)^(Q/(Q-1))) := by
  classical
  dsimp only
  obtain ⟨hr, hc⟩ := normal_matrix_interpolation_budgets Q R B lam z
    hQ hR hB hlam hcap hfeas hcol
  have hs : Q/(Q-1) ≠ 0 := ne_of_gt (div_pos (by linarith) (by linarith))
  constructor
  · intro i
    by_cases hi : i ∈ I
    · simpa only [if_pos hi] using hr i
    · simp only [if_neg hi, abs_zero, Real.zero_rpow hs, Finset.sum_const_zero]
      positivity
  · intro j
    apply le_trans _ (hc j)
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ I
    · simp only [if_pos hi, le_refl]
    · simp only [if_neg hi, abs_zero, Real.zero_rpow hs]
      exact Real.rpow_nonneg (abs_nonneg _) _

/-- The cross-family bound with the full weighted input, before the
choice of the level parameters and the final column deletion. -/
theorem interlace_retained_cross_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (I : Finset (Fin M)) (H : E →ₗ[ℝ] (Fin M → ℝ))
    (theta : Fin M → ℝ) (a v : Fin M → E) (lam : Fin M → ℝ)
    (x : E) (Q p r R B X : ℝ)
    (hQ : 2 ≤ Q) (hp : 1 < p) (hpQ : p < Q) (hpr : p ≤ r)
    (hgap : 1/r ≤ 1/p-1/Q) (hR : 0 < R) (hB : 1 ≤ B) (hX : 0 < X)
    (hretained : ∀ i ∈ I, (1/2 : ℝ) ≤ theta i)
    (hrows : ∀ i, H x i = theta i * @inner ℝ E _ (a i) x)
    (hlam : ∀ i, 0 ≤ lam i) (hcap : ∀ i, lam i*R^Q ≤ 1)
    (hfeas : ∀ i, (∑ j, |H (v i) j|^Q) ≤ R^Q)
    (hcol : ∀ j, (∑ i, lam i*|H (v i) j|^Q) ≤ B)
    (hn : ∀ i, innerₗ E (a i-v i) = lam i • momentGradient H Q (v i))
    (hx : (∑ j, |H x j|^p) ≤ X^p) :
    (∑ i, |if i ∈ I then @inner ℝ E _ (v i) x else 0|^r) ≤
      (2*X+(B/R)*X)^r := by
  classical
  let A := fun i j => if i ∈ I then lam i*(|H (v i) j|^(Q-2)*H (v i) j) else 0
  let f := fun i => if i ∈ I then @inner ℝ E _ (a i) x else 0
  obtain ⟨hrow, hcolumn⟩ := normal_matrix_retained_budgets I Q R B lam
    (fun i j => H (v i) j) hQ hR hB hlam hcap hfeas hcol
  have hf : (∑ i, |f i|^p) ≤ (2*X)^p := by
    apply retained_power_budget I theta (fun i => @inner ℝ E _ (a i) x)
      p X (by linarith) hX hretained
    calc
      _ = ∑ i : Fin M, |H x i|^p := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hrows i]
      _ ≤ X^p := hx
  have hb := interlace_output_exponent_le Q p r (by linarith) hgap
  have h := interlace_cross_power_budget A (H x) f Q p r (B/R) X (2*X)
    hQ hp hpQ hpr hb (div_pos (by linarith) hR) hX (by positivity)
    hrow hcolumn hx hf
  have he : ∀ i, f i-(∑ j, A i j*H x j) =
      if i ∈ I then @inner ℝ E _ (v i) x else 0 := by
    intro i
    by_cases hi : i ∈ I
    · simpa only [f, A, if_pos hi] using
        (interlace_normal_matrix_action H Q (lam i) (a i) (v i) x (hn i)).symm
    · simp [f, A, hi]
  simpa only [he] using h

theorem interlace_cross_constant (J omega Lstar Lk Lm R : ℝ)
    (hJ : 0 ≤ J) (homega : 0 < omega) (hR : 1 ≤ R)
    (hLm : 1 ≤ Lm) (hLk : 0 ≤ Lk) (hscale : Lk ≤ Lstar) :
    2*(Lk*R)+((8*J/omega)/(Lm*R))*(Lk*R) ≤
      (2+8*J/omega)*Lstar*R := by
  have hB : 0 ≤ 8*J/omega := by positivity
  have hLR : 1 ≤ Lm*R := by
    calc
      1 = (1 : ℝ)*1 := by norm_num
      _ ≤ Lm*R := mul_le_mul hLm hR zero_le_one (by linarith)
  have he : (8*J/omega)/(Lm*R) ≤ 8*J/omega := by
    apply (div_le_iff₀ (by linarith : 0 < Lm*R)).2
    calc
      8*J/omega = (8*J/omega)*1 := (mul_one _).symm
      _ ≤ (8*J/omega)*(Lm*R) := mul_le_mul_of_nonneg_left hLR hB
  have h1 := mul_le_mul_of_nonneg_right he (mul_nonneg hLk (by linarith : 0 ≤ R))
  have h2 := mul_le_mul_of_nonneg_left hscale
    (show 0 ≤ (2+8*J/omega)*R by positivity)
  calc
    _ ≤ 2*(Lk*R)+(8*J/omega)*(Lk*R) :=
      add_le_add_left h1 _
    _ = ((2+8*J/omega)*R)*Lk := by ring
    _ ≤ ((2+8*J/omega)*R)*Lstar := h2
    _ = _ := by ring

#print axioms retained_power_budget
#print axioms normal_matrix_retained_budgets
#print axioms interlace_retained_cross_bound
#print axioms interlace_cross_constant


/-- The exponents of the manuscript: 1/Q_m=(4J-m)/(8qJ). -/
noncomputable def interlaceLevelExponent (q : ℝ) (J : ℕ) (m : Fin (2*J)) : ℝ :=
  (8*q*(J : ℝ))/(4*(J : ℝ)-(m.val : ℝ))

/-- Every level satisfies the lower exponent bound, including level
zero. This does not require a preceding level, unlike the pairwise
arithmetic theorem. -/
theorem interlace_level_lower_bound (q : ℝ) (J : ℕ)
    (hq : 2 ≤ q) (hJ : 0 < J) (m : Fin (2*J)) :
    2 ≤ interlaceLevelExponent q J m := by
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hm : (m.val : ℝ) < 2*(J : ℝ) := by exact_mod_cast m.isLt
  have hm0 : 0 ≤ (m.val : ℝ) := by positivity
  have hd : 0 < 4*(J : ℝ)-(m.val : ℝ) := by linarith
  unfold interlaceLevelExponent
  apply (le_div_iff₀ hd).2
  calc
    2*(4*(J : ℝ)-(m.val : ℝ)) ≤ 2*(4*(J : ℝ)) := by
      linarith only [hm0]
    _ = 8*(J : ℝ) := by ring
    _ ≤ 8*q*(J : ℝ) := by
      have hq1 : 1 ≤ q := by linarith
      calc
        8*(J : ℝ) = (8*1)*(J : ℝ) := by ring
        _ ≤ 8*q*(J : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq1 (by norm_num)) hJr.le

#print axioms interlace_level_lower_bound

/-- The reciprocal gap, all positivity requirements for interpolation,
and the upper bound on the input exponent are obtained from the
actual level indices, without rounding real exponents. -/
theorem interlace_level_arithmetic (q : ℝ) (J : ℕ)
    (hq : 2 ≤ q) (hJ : 0 < J) (k m : Fin (2*J)) (hkm : k < m) :
    let Q := interlaceLevelExponent q J
    let r := 8*q*(J : ℝ)
    2 ≤ Q m ∧ 1 < Q k ∧ Q k < Q m ∧ Q k ≤ r ∧
      1/r ≤ 1/Q k-1/Q m := by
  dsimp only
  let r : ℝ := 8*q*(J : ℝ)
  let A : Fin (2*J) → ℝ := fun i => 4*(J : ℝ)-(i.val : ℝ)
  have hJr : 1 ≤ (J : ℝ) := by exact_mod_cast (show 1 ≤ J by omega)
  have hq0 : 0 < q := by linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hA (i : Fin (2*J)) : 2*(J : ℝ) ≤ A i ∧ A i ≤ 4*(J : ℝ) := by
    have hi : (i.val : ℝ) < 2*(J : ℝ) := by
      exact_mod_cast i.isLt
    have hi0 : 0 ≤ (i.val : ℝ) := by positivity
    dsimp [A]
    constructor <;> linarith
  have hAp (i : Fin (2*J)) : 0 < A i := by linarith [(hA i).1]
  have hQr (i : Fin (2*J)) : interlaceLevelExponent q J i = r/A i := rfl
  have hQp (i : Fin (2*J)) : 0 < interlaceLevelExponent q J i := by
    rw [hQr]
    exact div_pos hr (hAp i)
  have hQlow (i : Fin (2*J)) : 2*q ≤ interlaceLevelExponent q J i := by
    rw [hQr]
    apply (le_div_iff₀ (hAp i)).2
    calc
      2*q*A i ≤ 2*q*(4*(J : ℝ)) :=
        mul_le_mul_of_nonneg_left (hA i).2 (show 0 ≤ 2*q by positivity)
      _ = r := by dsimp [r]; ring
  have hQupper (i : Fin (2*J)) : interlaceLevelExponent q J i ≤ r := by
    rw [hQr]
    apply (div_le_iff₀ (hAp i)).2
    have h1 : 1 ≤ A i := by linarith [(hA i).1]
    exact (mul_one r).symm.trans_le (mul_le_mul_of_nonneg_left h1 hr.le)
  have hrec (i : Fin (2*J)) : 1/interlaceLevelExponent q J i = A i/r := by
    rw [hQr]
    field_simp [ne_of_gt hr, ne_of_gt (hAp i)]
  have hdiff : (1 : ℝ) ≤ (m.val : ℝ)-(k.val : ℝ) := by
    have hkm' : k.val < m.val := hkm
    have hn : k.val+1 ≤ m.val := by omega
    have hc : (k.val : ℝ)+1 ≤ (m.val : ℝ) := by exact_mod_cast hn
    linarith only [hc]
  have hgap : 1/r ≤ 1/interlaceLevelExponent q J k -
      1/interlaceLevelExponent q J m := by
    rw [hrec k, hrec m, ← sub_div]
    apply div_le_div_of_nonneg_right _ hr.le
    dsimp [A]
    linarith only [hdiff]
  have hstrict : 1/interlaceLevelExponent q J m <
      1/interlaceLevelExponent q J k := by
    linarith only [hgap, one_div_pos.mpr hr]
  have horder : interlaceLevelExponent q J k < interlaceLevelExponent q J m := by
    have hh := (div_lt_div_iff₀ (hQp m) (hQp k)).1 hstrict
    simpa only [one_mul] using hh
  exact ⟨by linarith [hQlow m], by linarith [hQlow k], horder, hQupper k, hgap⟩

/-- Apply the retained-output estimate to two actual levels.
The hypotheses on reciprocal gaps and output exponents are no longer
free: they follow from the level construction above. -/
theorem interlace_level_cross_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M J : ℕ} (q : ℝ) (hq : 2 ≤ q) (hJ : 0 < J)
    (k m : Fin (2*J)) (hkm : k < m)
    (I : Finset (Fin M)) (H : E →ₗ[ℝ] (Fin M → ℝ))
    (theta : Fin M → ℝ) (a v : Fin M → E) (lam : Fin M → ℝ)
    (x : E) (R B X : ℝ)
    (hR : 0 < R) (hB : 1 ≤ B) (hX : 0 < X)
    (hretained : ∀ i ∈ I, (1/2 : ℝ) ≤ theta i)
    (hrows : ∀ i, H x i = theta i * @inner ℝ E _ (a i) x)
    (hlam : ∀ i, 0 ≤ lam i)
    (hcap : ∀ i, lam i*R^(interlaceLevelExponent q J m) ≤ 1)
    (hfeas : ∀ i, (∑ j, |H (v i) j|^(interlaceLevelExponent q J m)) ≤
      R^(interlaceLevelExponent q J m))
    (hcol : ∀ j, (∑ i, lam i*|H (v i) j|^(interlaceLevelExponent q J m)) ≤ B)
    (hn : ∀ i, innerₗ E (a i-v i) =
      lam i • momentGradient H (interlaceLevelExponent q J m) (v i))
    (hx : (∑ j, |H x j|^(interlaceLevelExponent q J k)) ≤
      X^(interlaceLevelExponent q J k)) :
    (∑ i, |if i ∈ I then @inner ℝ E _ (v i) x else 0|^(8*q*(J : ℝ))) ≤
      (2*X+(B/R)*X)^(8*q*(J : ℝ)) := by
  obtain ⟨hQ, hp, hpQ, hpr, hgap⟩ := interlace_level_arithmetic q J hq hJ k m hkm
  exact interlace_retained_cross_bound I H theta a v lam x
    (interlaceLevelExponent q J m) (interlaceLevelExponent q J k)
    (8*q*(J : ℝ)) R B X hQ hp hpQ hpr hgap hR hB hX hretained
    hrows hlam hcap hfeas hcol hn hx

#print axioms interlace_level_arithmetic
#print axioms interlace_level_cross_bound


/-- The uniform row budget for the cross-level Gram matrices on the
retained labels. The exact balancing column budget is used, together
with the multiplier cap and the full (unrestricted) moment input. -/
theorem interlace_balanced_cross_rows
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M J : ℕ} (q : ℝ) (hq : 2 ≤ q) (hJ : 0 < J)
    (I : Finset (Fin M)) (H : E →ₗ[ℝ] (Fin M → ℝ))
    (theta : Fin M → ℝ) (a : Fin M → E)
    (v : Fin M → Fin (2*J) → E) (lam : Fin M → Fin (2*J) → ℝ)
    (L : Fin (2*J) → ℝ) (Lstar R omega : ℝ)
    (hR : 1 ≤ R) (homega : 0 < omega) (homega1 : omega ≤ 1/2)
    (hL : ∀ m, 2 ≤ L m) (hscale : ∀ m, L m ≤ Lstar)
    (hretained : ∀ i ∈ I, (1/2 : ℝ) ≤ theta i)
    (hrows : ∀ x : E, ∀ i, H x i = theta i * @inner ℝ E _ (a i) x)
    (hlam : ∀ i m, 0 ≤ lam i m)
    (hcap : ∀ i m, lam i m ≤ 1/(4*(L m*R)^(interlaceLevelExponent q J m)))
    (hfeas : ∀ i m, (∑ j, |H (v i m) j|^(interlaceLevelExponent q J m)) ≤
      (L m*R)^(interlaceLevelExponent q J m))
    (hcol : ∀ j m, (∑ i, lam i m*|H (v i m) j|^(interlaceLevelExponent q J m)) ≤
      8*(J : ℝ)/omega)
    (hn : ∀ i m, innerₗ E (a i-v i m) =
      lam i m • momentGradient H (interlaceLevelExponent q J m) (v i m))
    (k m : Fin (2*J)) (hkm : k < m) (i : Fin M) :
    (∑ j, |if j ∈ I then @inner ℝ E _ (v i k) (v j m) else 0|^(8*q*(J : ℝ))) ≤
      ((2+8*(J : ℝ)/omega)*Lstar*R)^(8*q*(J : ℝ)) := by
  classical
  have hJr : 1 ≤ (J : ℝ) := by
    exact_mod_cast (show 1 ≤ J by omega)
  have hRp : 0 < R := by linarith
  have hLpos : ∀ n, 0 < L n*R :=
    fun n => mul_pos (by linarith [hL n]) hRp
  have hB : 1 ≤ 8*(J : ℝ)/omega := by
    apply (le_div_iff₀ homega).2
    linarith only [hJr, homega1]
  have hcap' : ∀ j, lam j m*(L m*R)^(interlaceLevelExponent q J m) ≤ 1 := by
    intro j
    let T := (L m*R)^(interlaceLevelExponent q J m)
    have hT : 0 < T := Real.rpow_pos_of_pos (hLpos m) _
    have hfour : 0 < 4*T := by positivity
    have hbound : lam j m ≤ 1/(4*T) := hcap j m
    have h : lam j m*(4*T) ≤ 1 := (le_div_iff₀ hfour).1 hbound
    change lam j m*T ≤ 1
    have hprod : 0 ≤ lam j m*T := mul_nonneg (hlam j m) hT.le
    nlinarith only [h, hprod]
  have h := interlace_level_cross_bound q hq hJ k m hkm I H theta a
    (fun j => v j m) (fun j => lam j m) (v i k)
    (L m*R) (8*(J : ℝ)/omega) (L k*R)
    (hLpos m) hB (hLpos k) hretained (hrows (v i k))
    (fun j => hlam j m) hcap' (fun j => hfeas j m)
    (fun j => hcol j m) (fun j => hn j m) (hfeas i k)
  have hC := interlace_cross_constant (J : ℝ) omega Lstar (L k) (L m) R
    (by linarith) homega hR (by linarith [hL m]) (by linarith [hL k]) (hscale k)
  have hr : 0 ≤ 8*q*(J : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hB0 : 0 ≤ 8*(J : ℝ)/omega := by linarith only [hB]
  have hbase : 0 ≤ 2*(L k*R)+((8*(J : ℝ)/omega)/(L m*R))*(L k*R) :=
    add_nonneg (mul_nonneg (by norm_num) (hLpos k).le)
      (mul_nonneg (div_nonneg hB0 (hLpos m).le) (hLpos k).le)
  calc
    _ = ∑ j, |if j ∈ I then @inner ℝ E _ (v j m) (v i k) else 0|^(8*q*(J : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ I
      · simp only [if_pos hj]
        rw [real_inner_comm (v i k) (v j m)]
      · simp only [if_neg hj]
    _ ≤ (2*(L k*R)+((8*(J : ℝ)/omega)/(L m*R))*(L k*R))^(8*q*(J : ℝ)) := h
    _ ≤ _ := Real.rpow_le_rpow hbase hC hr

#print axioms interlace_balanced_cross_rows


/-- The total power budget of a matrix with uniformly bounded rows
controls the number of columns exceeding the manuscript threshold. -/
theorem interlace_discard_columns {M : ℕ}
    (I0 : Finset (Fin M)) (T : Fin M → Fin M → ℝ)
    (r A omega : ℝ) (hr : 1 ≤ r) (hA : 0 < A) (homega : 0 < omega)
    (hrow : ∀ i, (∑ j, |T i j|^r) ≤ A^r) :
    let C := (4/omega)^(1/r)*A
    ∃ I : Finset (Fin M), I ⊆ I0 ∧
      (((I0 \ I).card : ℝ) ≤ omega*(M : ℝ)/4) ∧
      ∀ j ∈ I, (∑ i, |T i j|^r) ≤ C^r := by
  classical
  dsimp only
  let C := (4/omega)^(1/r)*A
  let w := fun j : Fin M => ∑ i : Fin M, |T i j|^r
  let I := I0.filter (fun j => w j ≤ C^r)
  have hr0 : 0 < r := by linarith
  have hbase : 0 < 4/omega := by positivity
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hbase _) hA
  have hCp : C^r = (4/omega)*A^r := by
    dsimp [C]
    rw [Real.mul_rpow (Real.rpow_nonneg hbase.le _) hA.le,
      ← Real.rpow_mul hbase.le, div_mul_cancel₀ _ (ne_of_gt hr0), Real.rpow_one]
  have hw : ∀ j, 0 ≤ w j :=
    fun j => Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  have htotal : (∑ j, w j) ≤ (M : ℝ)*A^r := by
    calc
      _ = ∑ i : Fin M, ∑ j : Fin M, |T i j|^r := by
        dsimp [w]
        exact Finset.sum_comm
      _ ≤ ∑ _i : Fin M, A^r := Finset.sum_le_sum (fun i _ => hrow i)
      _ = _ := by simp
  have hc := large_entries_count (Finset.univ : Finset (Fin M)) w
    (C^r) ((M : ℝ)*A^r) (Real.rpow_pos_of_pos hC _)
    (fun j _ => hw j) htotal
  have hsub : I0 \ I ⊆ Finset.univ.filter (fun j => C^r ≤ w j) := by
    intro j hj
    obtain ⟨hj0, hjI⟩ := Finset.mem_sdiff.mp hj
    have hnot : ¬ w j ≤ C^r :=
      fun hh => hjI (Finset.mem_filter.mpr ⟨hj0, hh⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lt_of_not_ge hnot).le⟩
  have hcard : ((I0 \ I).card : ℝ) ≤
      ((Finset.univ.filter (fun j => C^r ≤ w j)).card : ℝ) := by
    have hn : (I0 \ I).card ≤
        (Finset.univ.filter (fun j => C^r ≤ w j)).card :=
      Finset.card_le_card hsub
    exact_mod_cast hn
  have hA' : 0 < A^r := Real.rpow_pos_of_pos hA _
  have hquot : (M : ℝ)*A^r/C^r = omega*(M : ℝ)/4 := by
    rw [hCp]
    field_simp [ne_of_gt homega, ne_of_gt hA']; ring
  refine ⟨I, Finset.filter_subset _ _, hcard.trans (hc.trans_eq hquot), ?_⟩
  intro j hj
  exact (Finset.mem_filter.mp hj).2

/-- Masking output labels cannot increase a finite power sum. -/
theorem interlace_mask_power_budget {M : ℕ}
    (I : Finset (Fin M)) (f : Fin M → ℝ) (r A : ℝ)
    (hr : 0 < r) (h : (∑ j, |f j|^r) ≤ A^r) :
    (∑ j, |if j ∈ I then f j else 0|^r) ≤ A^r := by
  classical
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ∈ I
  · simp only [if_pos hj, le_refl]
  · simp only [if_neg hj, abs_zero, Real.zero_rpow (ne_of_gt hr)]
    exact Real.rpow_nonneg (abs_nonneg _) _

/-- On the retained set, the symmetrization has the sum of the row
and column radii as a power budget, and is symmetric. -/
theorem interlace_symmetrized_budget {M : ℕ}
    (I : Finset (Fin M)) (T : Fin M → Fin M → ℝ)
    (r A C : ℝ) (hr : 1 ≤ r) (hA : 0 < A) (hC : 0 < C)
    (hrow : ∀ i ∈ I, (∑ j, |T i j|^r) ≤ A^r)
    (hcol : ∀ i ∈ I, (∑ j, |T j i|^r) ≤ C^r) :
    let B := fun i j => T i j + T j i
    (∀ i j, B i j = B j i) ∧
      ∀ i ∈ I, (∑ j, |if j ∈ I then B i j else 0|^r) ≤ (A+C)^r := by
  classical
  dsimp only
  refine ⟨fun i j => add_comm _ _, ?_⟩
  intro i hi
  let f := fun j => if j ∈ I then T i j else 0
  let g := fun j => if j ∈ I then T j i else 0
  have hf := interlace_mask_power_budget I (fun j => T i j) r A
    (by linarith) (hrow i hi)
  have hg := interlace_mask_power_budget I (fun j => T j i) r C
    (by linarith) (hcol i hi)
  have h := finite_power_budget_add f g r A C hr hA hC hf hg
  have he : ∀ j, f j+g j = if j ∈ I then T i j+T j i else 0 := by
    intro j
    by_cases hj : j ∈ I <;> simp [f, g, hj]
  simpa only [he] using h

#print axioms interlace_discard_columns
#print axioms interlace_mask_power_budget
#print axioms interlace_symmetrized_budget

end PTInterlace

