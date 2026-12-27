import LPChunks.PursuitLemmaAssembly

namespace PTInterlace

open scoped RealInnerProductSpace

/-- Section 3, with the actual product space and coordinate projection.
No Gram factorization or auxiliary contraction is supplied by the caller. -/
theorem pursuit_from_parity_means
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : ℕ} [Nonempty (Fin M)] (U V : Fin M → E) (y : E)
    (r P e : ℝ) (hr : 1 < r) (he : 0 < e) (he1 : e ≤ 1) (hP : 1 ≤ P)
    (hU : ∀ i, ‖U i‖ ≤ 1) (hV : ∀ i, ‖V i‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (f : Fin M → ℝ) :
    let W := fun i => (1/2 : ℝ) • (U i + V i)
    let D := fun i => (1/2 : ℝ) • (U i - V i)
    let B := fun i j => (1/2 : ℝ)*(⟪U i,V j⟫ + ⟪V i,U j⟫)
    (∀ i, (∑ j, |B i j|^r) ≤ P^r) →
    (∑ j, |⟪W j,y⟫|^(2*r)) ≤ (P/e)^(2*r) →
    (∀ j, |f j - ⟪W j,y⟫| ≤ e) →
    ∃ (n : ℕ) (i : ℕ → Fin M) (c : ℕ → ℝ) (u : E),
      (n : ℝ)*e^2 ≤ 1 ∧
      (∑ k ∈ Finset.range n, (c k)^2) ≤ 1 ∧
      (∑ k ∈ Finset.range n, |c k|) ≤ 1/e ∧
      ‖u‖ ≤ 1 ∧
      (∑ j, |2*⟪D j,u⟫|^(2*r)) ≤ (4*(P/e))^(2*r) ∧
      ∀ j, |f j-(∑ k ∈ Finset.range n, c k*B j (i k))-2*⟪D j,u⟫| ≤ 5*e/2 := by
  intro W D B hrow hm hf
  let G : Fin M → WithLp 2 (E × E) := fun j => (WithLp.equiv 2 _).symm (W j,D j)
  let x : WithLp 2 (E × E) := (WithLp.equiv 2 _).symm (y,0)
  let K : WithLp 2 (E × E) →ₗ[ℝ] E :=
    { toFun := fun z => z.snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hG (j : Fin M) : ‖G j‖ ≤ 1 := by
    have hsq : ‖G j‖^2 = (‖U j‖^2 + ‖V j‖^2)/2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖W j‖^2 + ‖D j‖^2 = _
      simp only [← real_inner_self_eq_norm_sq, W,D,real_inner_smul_left,
        real_inner_smul_right,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
      ring
    nlinarith [norm_nonneg (U j),norm_nonneg (V j),hU j,hV j]
  have hx : ‖x‖ ≤ 1 := by
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖y‖^2+‖(0:E)‖^2) ≤ 1
    simpa [Real.sqrt_sq (norm_nonneg y)] using hy
  have heval (j : Fin M) : ⟪G j,x⟫ = ⟪W j,y⟫ := by
    change ⟪W j,y⟫ + ⟪D j,(0:E)⟫ = _
    simp
  have hmem : x ∈ momentSublevel (pursuitMomentMap G) (2*r) ((P/e)^(2*r)) := by
    change (∑ j, |⟪G j,x⟫|^(2*r)) ≤ _
    simp_rw [heval]
    exact hm
  refine pursuit_lemma_assembly G D B K r P e hr (by linarith) he he1 hP hG
    ⟨x,hmem⟩ hx (fun _ => rfl) rfl (fun z => z.norm_snd_le) ?_ ?_ hrow f ?_
  · intro i j
    change ⟪W i,W j⟫ + ⟪D i,D j⟫ = B i j + 2*⟪D i,D j⟫
    have h : ⟪W i,W j⟫ = B i j + ⟪D i,D j⟫ :=
      interlace_mean_residual_gram (U i) (V i) (U j) (V j)
    rw [h]
    ring
  · intro i j
    unfold B
    rw [real_inner_comm (U i),real_inner_comm (V i),add_comm]
  · intro j
    change |f j - ⟪G j,x⟫| ≤ e
    rw [heval]
    exact hf j

#print axioms pursuit_from_parity_means

/-- Apply the actual parity-mean pursuit only to retained labels.
Padding the rejected rows by zero preserves the Hilbert geometry and
the moment radius. Every selected occurrence can be assigned an
actual retained label, with no increase in the coefficient budget. -/
theorem pursuit_on_retained_means
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : ℕ} (I : Finset (Fin M)) (hI : I.Nonempty)
    (U V : Fin M → E) (y : E) (r P e : ℝ)
    (hr : 1 < r) (he : 0 < e) (he1 : e ≤ 1) (hP : 1 ≤ P)
    (hU : ∀ i ∈ I, ‖U i‖ ≤ 1) (hV : ∀ i ∈ I, ‖V i‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (f : Fin M → ℝ) :
    let W := fun i => (1/2 : ℝ) • (U i + V i)
    let D := fun i => (1/2 : ℝ) • (U i - V i)
    let B := fun i j => (1/2 : ℝ)*(⟪U i,V j⟫ + ⟪V i,U j⟫)
    (∀ i ∈ I, (∑ j, |if j ∈ I then B i j else 0|^r) ≤ P^r) →
    (∑ j, |if j ∈ I then ⟪W j,y⟫ else 0|^(2*r)) ≤ (P/e)^(2*r) →
    (∀ j ∈ I, |f j - ⟪W j,y⟫| ≤ e) →
    ∃ (n : ℕ) (i : ℕ → Fin M) (c : ℕ → ℝ) (u : E),
      (∀ k, i k ∈ I) ∧
      (n : ℝ)*e^2 ≤ 1 ∧
      (∑ k ∈ Finset.range n, (c k)^2) ≤ 1 ∧
      (∑ k ∈ Finset.range n, |c k|) ≤ 1/e ∧
      ‖u‖ ≤ 1 ∧
      (∑ j, |if j ∈ I then 2*⟪D j,u⟫ else 0|^(2*r)) ≤
        (4*(P/e))^(2*r) ∧
      ∀ j ∈ I, |f j-(∑ k ∈ Finset.range n, c k*B j (i k))-2*⟪D j,u⟫| ≤ 5*e/2 := by
  classical
  intro W D B hrow hm hf
  obtain ⟨i0,hi0⟩ := hI
  letI : Nonempty (Fin M) := ⟨i0⟩
  let U' := fun i => if i ∈ I then U i else 0
  let V' := fun i => if i ∈ I then V i else 0
  let f' := fun i => if i ∈ I then f i else 0
  let W' := fun i => (1/2 : ℝ) • (U' i + V' i)
  let D' := fun i => (1/2 : ℝ) • (U' i - V' i)
  let B' := fun i j => (1/2 : ℝ)*(⟪U' i,V' j⟫ + ⟪V' i,U' j⟫)
  have hU' : ∀ i, ‖U' i‖ ≤ 1 := by
    intro i
    by_cases hi : i ∈ I
    · simpa [U',hi] using hU i hi
    · simp [U',hi]
  have hV' : ∀ i, ‖V' i‖ ≤ 1 := by
    intro i
    by_cases hi : i ∈ I
    · simpa [V',hi] using hV i hi
    · simp [V',hi]
  have hW' (j : Fin M) : ⟪W' j,y⟫ =
      if j ∈ I then ⟪W j,y⟫ else 0 := by
    by_cases hj : j ∈ I <;> simp [W',W,U',V',hj]
  have hD' (j : Fin M) (u : E) : 2*⟪D' j,u⟫ =
      if j ∈ I then 2*⟪D j,u⟫ else 0 := by
    by_cases hj : j ∈ I <;> simp [D',D,U',V',hj]
  have hB' (i j : Fin M) : B' i j =
      if i ∈ I then (if j ∈ I then B i j else 0) else 0 := by
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
      simp [B',B,U',V',hi,hj]
  have hrow' : ∀ i, (∑ j, |B' i j|^r) ≤ P^r := by
    intro i
    by_cases hi : i ∈ I
    · simp only [hB',if_pos hi]
      exact hrow i hi
    · simp only [hB',if_neg hi,abs_zero,
        Real.zero_rpow (show r ≠ 0 by linarith),Finset.sum_const_zero]
      positivity
  have hm' : (∑ j, |⟪W' j,y⟫|^(2*r)) ≤ (P/e)^(2*r) := by
    simp only [hW']
    exact hm
  have hf' : ∀ j, |f' j - ⟪W' j,y⟫| ≤ e := by
    intro j
    by_cases hj : j ∈ I
    · simp only [f',hW',if_pos hj]
      exact hf j hj
    · simpa only [f',hW',if_neg hj,sub_zero,abs_zero] using he.le
  obtain ⟨n,a,b,u,hn,hsq,hb,hu,hd,ha⟩ :=
    pursuit_from_parity_means U' V' y r P e hr he he1 hP hU' hV' hy f'
      hrow' hm' hf'
  let i := fun k => if a k ∈ I then a k else i0
  let c := fun k => if a k ∈ I then b k else 0
  refine ⟨n,i,c,u,?_,hn,?_,?_,hu,?_,?_⟩
  · intro k
    by_cases hk : a k ∈ I <;> simp [i,hk,hi0]
  · refine le_trans (Finset.sum_le_sum (fun k _ => ?_)) hsq
    by_cases hk : a k ∈ I
    · simp [c,hk]
    · simp [c,hk,sq_nonneg]
  · refine le_trans (Finset.sum_le_sum (fun k _ => ?_)) hb
    by_cases hk : a k ∈ I
    · simp [c,hk]
    · simp [c,hk,abs_nonneg]
  · change (∑ j, |if j ∈ I then 2*⟪D j,u⟫ else 0|^(2*r)) ≤ _
    change (∑ j, |2*⟪D' j,u⟫|^(2*r)) ≤ _ at hd
    simpa only [hD'] using hd
  · intro j hj
    have hsum : (∑ k ∈ Finset.range n, c k*B j (i k)) =
        ∑ k ∈ Finset.range n, b k*B' j (a k) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : a k ∈ I <;> simp [i,c,hB',hj,hk]
    have hh := ha j
    change |f' j-(∑ k ∈ Finset.range n, b k*B' j (a k))-2*⟪D' j,u⟫| ≤ _ at hh
    rw [hsum]
    simpa only [f',if_pos hj,hD'] using hh

#print axioms pursuit_on_retained_means

/-- The initial moment on retained indices follows from the weighted
moment of the input and the normal equations at each projection
level. The same cross interpolation used for the mixed Gram rows
applies to this input; no moment assumption on the means is needed. -/
theorem retained_initial_moment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N : ℕ} (hN : 0 < N) (I : Finset (Fin M))
    (H : E →ₗ[ℝ] (Fin M → ℝ))
    (theta : Fin M → ℝ) (a : Fin M → E)
    (v : Fin M → Fin N → E) (lam : Fin M → Fin N → ℝ)
    (y : E) (p r B X R0 : ℝ) (Q R : Fin N → ℝ)
    (hp : 1 < p) (hpr : p ≤ r) (hr : 1 ≤ r)
    (hB : 1 ≤ B) (hX : 0 < X) (hR0 : 0 < R0)
    (hQ : ∀ m, 2 ≤ Q m) (hpQ : ∀ m, p < Q m)
    (hgap : ∀ m, 1/r ≤ 1/p-1/Q m) (hR : ∀ m, R0 ≤ R m)
    (hret : ∀ i ∈ I, (1/2 : ℝ) ≤ theta i)
    (hrows : ∀ i, H y i = theta i * ⟪a i,y⟫)
    (hlam : ∀ i m, 0 ≤ lam i m)
    (hcap : ∀ i m, lam i m*(R m)^(Q m) ≤ 1)
    (hfeas : ∀ i m, (∑ j, |H (v i m) j|^(Q m)) ≤ (R m)^(Q m))
    (hcol : ∀ j m, (∑ i, lam i m*|H (v i m) j|^(Q m)) ≤ B)
    (hn : ∀ i m, innerₗ E (a i-v i m) = lam i m • momentGradient H (Q m) (v i m))
    (hy : (∑ j, |H y j|^p) ≤ X^p) :
    let W := fun i => (1/(N : ℝ)) • (∑ m, v i m)
    (∑ i, |if i ∈ I then ⟪W i,y⟫ else 0|^(2*r)) ≤
      (2*X+(B/R0)*X)^(2*r) := by
  classical
  intro W
  let A := 2*X+(B/R0)*X
  have hA : 0 < A := by dsimp [A]; positivity
  let g := fun (m : Fin N) (i : Fin M) =>
    if i ∈ I then ⟪v i m,y⟫ else 0
  have hg (m : Fin N) : (∑ i, |g m i|^r) ≤ A^r := by
    have hRm : 0 < R m := hR0.trans_le (hR m)
    have h := interlace_retained_cross_bound I H theta a
      (fun i => v i m) (fun i => lam i m) y
      (Q m) p r (R m) B X (hQ m) hp (hpQ m) hpr (hgap m)
      hRm hB hX hret hrows (fun i => hlam i m) (fun i => hcap i m)
      (fun i => hfeas i m) (fun j => hcol j m) (fun i => hn i m) hy
    have hdiv : B/R m ≤ B/R0 :=
      div_le_div_of_nonneg_left (by linarith) hR0 (hR m)
    have hrad : 2*X+(B/R m)*X ≤ A :=
      add_le_add_left (mul_le_mul_of_nonneg_right hdiv hX.le) _
    exact h.trans (Real.rpow_le_rpow (by positivity) hrad (by linarith))
  let w : Fin N → ℝ := fun _ => 1/(N : ℝ)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hw : ∀ m, 0 ≤ w m := fun _ => (one_div_pos.mpr hNr).le
  have hw1 : (∑ m, w m) = 1 := by
    simp only [w,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [ne_of_gt hNr]
  have havg := interlace_weighted_average_budget g w r A hr hw hw1 hg
  have heval (i : Fin M) :
      (if i ∈ I then ⟪W i,y⟫ else 0) = ∑ m, w m*g m i := by
    by_cases hi : i ∈ I
    · simp only [if_pos hi,W,real_inner_smul_left, sum_inner,w,g,← Finset.mul_sum]
    · simp [hi,w,g]
  have hm : (∑ i, |if i ∈ I then ⟪W i,y⟫ else 0|^r) ≤ A^r := by
    simp only [heval]
    exact havg
  exact finite_power_budget_mono (fun i => if i ∈ I then ⟪W i,y⟫ else 0)
    r (2*r) A (by linarith) (by linarith) hA hm

#print axioms retained_initial_moment

end PTInterlace

