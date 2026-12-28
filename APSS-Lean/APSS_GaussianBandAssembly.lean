import APSS_GaussianNetTests

open MeasureTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Both sorts of net tests have the manuscript's minimum Lipschitz scale,
with the local bound derived from the actual capped test vectors. -/
theorem netGaussianTest_lipschitz {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {p v θ u L : ℝ} (hp : 0 < p) (hp2 : p < 2) (hv : 0 < v)
    (hθu : 0 ≤ θ*u) (hρ : 1 ≤ 1/p+1/v) (hρ' : 1/p+1/v ≤ 3/2)
    (hglobal : ∀ (x : Fin n → ℝ) (y : Fin m → ℝ),
      (∑ j, |x j|^p ≤ 1) → (∑ i, |y i|^v ≤ 1) →
      (∑ i, ∑ j, (B i j)^2 * (x j)^2 * (y i)^2) ≤ 1/L)
    (hcol : ∀ j, ∑ i, (B i j)^2 ≤ Real.exp (-2*θ*u))
    (Nc : Finset (Fin n) → Finset (Fin n → ℝ))
    (Nr : Finset (Fin m) → Finset (Fin m → ℝ))
    (hNc : ∀ S, S.Nonempty → ∀ z ∈ Nc S,
      supportedCappedBall S p (Real.exp (θ*u/2)/(S.card:ℝ)) z)
    (hNr : ∀ S, S.Nonempty → ∀ z ∈ Nr S,
      supportedCappedBall S v (Real.exp (θ*u/2)/(S.card:ℝ)) z)
    (a : twoSidedNetPairs B Nc Nr) :
    LipschitzWith (levelSigma L (Real.exp (-θ*u)) (netPairLevel a.val))
      (netGaussianTest B p v (Real.exp (θ*u/2)) a.val) := by
  rcases a with ⟨a,ha⟩
  cases a with
  | inl a =>
    obtain ⟨hs,hc,hz⟩ := (mem_connectedNetPairs _ _ _).1 (Finset.inl_mem_disjSum.mp ha)
    have hz' := (hNc _ hs _ hz).2
    have hh : (1:ℝ) ≤ (a.1.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    letI := cappedTest_nonempty m hv (by positivity : 0 ≤ Real.exp (θ*u/2)/(a.1.card:ℝ))
    apply truncated_level_lipschitz B
    · intro y
      exact hglobal a.2 y.val hz'.1 y.property.1
    · intro y
      exact truncated_matrix_energy B a.2 y.val p v θ u a.1.card hp hp2 hv hθu hh hρ hρ'
        hz'.1 hz'.2 y.property.2 hcol
  | inr a =>
    obtain ⟨hs,hc,hz⟩ := (mem_connectedNetPairs _ _ _).1 (Finset.inr_mem_disjSum.mp ha)
    have hz' := (hNr _ hs _ hz).2
    have hh : (1:ℝ) ≤ (a.1.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    letI := cappedTest_nonempty n hp (by positivity : 0 ≤ Real.exp (θ*u/2)/(a.1.card:ℝ))
    apply truncated_level_lipschitz B
    · intro x
      exact hglobal x.val a.2 x.property.1 hz'.1
    · intro x
      exact truncated_matrix_energy B x.val a.2 p v θ u a.1.card hp hp2 hv hθu hh hρ hρ'
        x.property.1 x.property.2 hz'.2 hcol

/-- Hölder's inequality relates the bilinear test to the fixed-vector output norm. -/
theorem massBilinear_le_output {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) {q v : ℝ} (hqv : q.HolderConjugate v)
    (hy : ∑ i, |y i|^v ≤ 1) :
    |massBilinear B x y| ≤ (∑ i, |∑ j, B i j*x j|^q)^(1/q) := by
  rw [massBilinear,Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  have H := Real.inner_le_Lp_mul_Lq Finset.univ (fun i => |∑ j, B i j*x j|)
    (fun i => |y i|) hqv
  simp only [abs_abs] at H
  refine H.trans (mul_le_of_le_one_right (by positivity) ?_)
  simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity : 0 ≤ ∑ i, |y i|^v)
    hy (div_nonneg zero_le_one hqv.right_pos.le)

theorem netGaussianTest_column_upper {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {p q v R : ℝ} (hqv : q.HolderConjugate v) (hR : 0 ≤ R)
    (a : NetPair (Fin n)) (w : GSpace (m*n)) :
    netGaussianTest B p v R (.inl a) w ≤
      (∑ i, |∑ j, gaussianMatrix B w i j*a.2 j|^q)^(1/q) := by
  letI := cappedTest_nonempty m hqv.right_pos (div_nonneg hR (Nat.cast_nonneg a.1.card))
  unfold netGaussianTest gaussianTruncatedSup
  apply ciSup_le
  intro y
  rw [gaussianBilinear_eq]
  exact massBilinear_le_output _ a.2 y.val hqv y.property.1

theorem netGaussianTest_row_upper {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {p t v R : ℝ} (hpt : p.HolderConjugate t) (hR : 0 ≤ R)
    (a : NetPair (Fin m)) (w : GSpace (m*n)) :
    netGaussianTest B p v R (.inr a) w ≤
      (∑ j, |∑ i, gaussianMatrix B w i j*a.2 i|^t)^(1/t) := by
  letI := cappedTest_nonempty n hpt.left_pos (div_nonneg hR (Nat.cast_nonneg a.1.card))
  unfold netGaussianTest gaussianTruncatedSup
  apply ciSup_le
  intro x
  rw [gaussianBilinear_eq,← massBilinear_transpose]
  exact massBilinear_le_output _ a.2 x.val hpt.symm x.property.1

/-- Concrete domination of the operator by the maximum over both net families.
The constant is the product of the mass bound and the half-net loss. -/
theorem gaussianNet_operator_pointwise {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {p q u : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) (hu : 0 < u)
    (hcol : ∀ j, ((columnSupport B j).card : ℝ) ≤ Real.exp (2*q*u))
    (hrow : ∀ i, ((rowSupport B i).card : ℝ) ≤ Real.exp (2*(p/(p-1))*u))
    (Nc : Finset (Fin n) → Finset (Fin n → ℝ))
    (Nr : Finset (Fin m) → Finset (Fin m → ℝ))
    (hNc : ∀ S, S.Nonempty → ∀ z ∈ Nc S,
      supportedCappedBall S p (Real.exp ((1-q/2)*u/2)/(S.card:ℝ)) z)
    (hNr : ∀ S, S.Nonempty → ∀ z ∈ Nr S,
      supportedCappedBall S (q/(q-1)) (Real.exp ((1-q/2)*u/2)/(S.card:ℝ)) z)
    (hcoverC : ∀ S, S.Nonempty → ∀ x,
      supportedCappedBall S p (Real.exp ((1-q/2)*u/2)/(S.card:ℝ)) x →
      ∃ z ∈ Nc S, supportedCappedBall S p (Real.exp ((1-q/2)*u/2)/(S.card:ℝ)) (fun i => 2*(x i-z i)))
    (hcoverR : ∀ S, S.Nonempty → ∀ x,
      supportedCappedBall S (q/(q-1)) (Real.exp ((1-q/2)*u/2)/(S.card:ℝ)) x →
      ∃ z ∈ Nr S, supportedCappedBall S (q/(q-1)) (Real.exp ((1-q/2)*u/2)/(S.card:ℝ))
        (fun i => 2*(x i-z i)))
    {M : ℕ} [Nonempty (Fin M)] (e : Fin M ≃ twoSidedNetPairs B Nc Nr)
    (w : GSpace (m*n)) :
    matrixOperator p q (gaussianMatrix B w) ≤
      48*((p/(p-1))/(1-q/2))^(1/q) *
        Finset.univ.sup' Finset.univ_nonempty (fun j =>
          netGaussianTest B p (q/(q-1)) (Real.exp ((1-q/2)*u/2)) (e j).val w) := by
  classical
  let v := q/(q-1)
  let R := Real.exp ((1-q/2)*u/2)
  let f := fun j : Fin M => netGaussianTest B p v R (e j).val w
  let V := Finset.univ.sup' Finset.univ_nonempty f
  have hp0 : 0 < p := by linarith
  have hq : 1 < q := hp.trans_le hpq
  have hv0 : 0 < v := by dsimp [v]; positivity
  have hR : 0 < R := Real.exp_pos _
  have hf (j : Fin M) : 0 ≤ f j := netGaussianTest_nonneg B hp0 hv0 hR.le Nc Nr hNc hNr (e j) w
  have hV : 0 ≤ V := by
    obtain ⟨j⟩ := (inferInstance : Nonempty (Fin M))
    exact (hf j).trans (Finset.le_sup' f (Finset.mem_univ j))
  have htestC : ∀ S : Finset (Fin n), S.Nonempty → CutConnected (columnNeighbors B) S →
      ∀ z ∈ Nc S, ∀ y, cappedPowerBall v (R/(S.card:ℝ)) y →
      |massBilinear (gaussianMatrix B w) z y| ≤ V := by
    intro S hs hc z hz y hy
    let a : twoSidedNetPairs B Nc Nr := ⟨.inl ⟨S,z⟩,Finset.inl_mem_disjSum.mpr
      ((mem_connectedNetPairs _ _ _).2 ⟨hs,hc,hz⟩)⟩
    have H := netGaussianTest_column_le B hp0 hv0 (⟨S,z⟩ : NetPair (Fin n)) (hNc S hs z hz) y hy w
    have hmax := Finset.le_sup' f (Finset.mem_univ (e.symm a))
    have he : e (e.symm a) = a := e.apply_symm_apply a
    exact H.trans (by simpa only [f,he,a] using hmax)
  have htestR : ∀ S : Finset (Fin m), S.Nonempty →
      CutConnected (columnNeighbors (fun j i => B i j)) S →
      ∀ z ∈ Nr S, ∀ x, cappedPowerBall p (R/(S.card:ℝ)) x →
      |massBilinear (fun j i => gaussianMatrix B w i j) z x| ≤ V := by
    intro S hs hc z hz x hx
    let a : twoSidedNetPairs B Nc Nr := ⟨.inr ⟨S,z⟩,Finset.inr_mem_disjSum.mpr
      ((mem_connectedNetPairs _ _ _).2 ⟨hs,hc,hz⟩)⟩
    have H := netGaussianTest_row_le B hp0 hv0 (⟨S,z⟩ : NetPair (Fin m)) (hNr S hs z hz) x hx w
    have hmax := Finset.le_sup' f (Finset.mem_univ (e.symm a))
    have he : e (e.symm a) = a := e.apply_symm_apply a
    exact H.trans (by simpa only [f,he,a] using hmax)
  have htestsC := columnMassTests_from_nets B (gaussianMatrix B w) hp0 hR Nc hcoverC htestC
  have htestsR := columnMassTests_from_nets (fun j i => B i j)
    (fun j i => gaussianMatrix B w i j) hv0 hR Nr hcoverR htestR
  have H := connected_mass_manuscript B (gaussianMatrix B w) hp hpq hq2 hu
    (V := 2*V) (by positivity) (fun i j hij => by simp [gaussianMatrix,hij]) hcol hrow htestsC htestsR
  change matrixOperator p q (gaussianMatrix B w) ≤ 48*((p/(p-1))/(1-q/2))^(1/q)*V
  convert H using 1; ring

/-- Uniform fixed-vector Gaussian means dominate the mean of every concrete
two-sided net test. Its integrability is derived, not assumed. -/
theorem netGaussianTest_mean {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {p q t v R γ : ℝ} (hpt : p.HolderConjugate t) (hqv : q.HolderConjugate v)
    (hR : 0 ≤ R)
    (Nc : Finset (Fin n) → Finset (Fin n → ℝ))
    (Nr : Finset (Fin m) → Finset (Fin m → ℝ))
    (hNc : ∀ S, S.Nonempty → ∀ z ∈ Nc S, supportedCappedBall S p (R/(S.card:ℝ)) z)
    (hNr : ∀ S, S.Nonempty → ∀ z ∈ Nr S, supportedCappedBall S v (R/(S.card:ℝ)) z)
    (hmeanC : ∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) →
      let g := fun w => (∑ i, |∑ j, gaussianMatrix B w i j*x j|^q)^(1/q)
      Integrable g (stdGaussianE (m*n)) ∧ (∫ w, g w ∂stdGaussianE (m*n)) ≤ γ)
    (hmeanR : ∀ y : Fin m → ℝ, (∑ i, |y i|^v ≤ 1) →
      let g := fun w => (∑ j, |∑ i, gaussianMatrix B w i j*y i|^t)^(1/t)
      Integrable g (stdGaussianE (m*n)) ∧ (∫ w, g w ∂stdGaussianE (m*n)) ≤ γ)
    (a : twoSidedNetPairs B Nc Nr)
    (hm : Measurable (netGaussianTest B p v R a.val)) :
    (∫ w, netGaussianTest B p v R a.val w ∂stdGaussianE (m*n)) ≤ γ := by
  have hnonneg := netGaussianTest_nonneg B hpt.left_pos hqv.right_pos hR Nc Nr hNc hNr a
  rcases a with ⟨a,ha⟩
  cases a with
  | inl a =>
    obtain ⟨hs,hc,hz⟩ := (mem_connectedNetPairs _ _ _).1 (Finset.inl_mem_disjSum.mp ha)
    obtain ⟨hi,he⟩ := hmeanC a.2 (hNc _ hs _ hz).2.1
    have hdom := fun w => netGaussianTest_column_upper B hqv hR a w (p := p)
    have hint : Integrable (netGaussianTest B p v R (.inl a)) (stdGaussianE (m*n)) :=
      hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (hnonneg w)]
        exact hdom w)
    exact (integral_mono hint hi hdom).trans he
  | inr a =>
    obtain ⟨hs,hc,hz⟩ := (mem_connectedNetPairs _ _ _).1 (Finset.inr_mem_disjSum.mp ha)
    obtain ⟨hi,he⟩ := hmeanR a.2 (hNr _ hs _ hz).2.1
    have hdom := fun w => netGaussianTest_row_upper B hpt hR a w (v := v)
    have hint : Integrable (netGaussianTest B p v R (.inr a)) (stdGaussianE (m*n)) :=
      hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (hnonneg w)]
        exact hdom w)
    exact (integral_mono hint hi hdom).trans he

/-- The concrete single-band Gaussian estimate. All support nets, enumeration,
level counts, local variances and the operator domination are constructed in
the proof. Only the global weak-variance and fixed-vector mean inequalities
are supplied as hypotheses, together with the deterministic normalization. -/
theorem gaussian_band_operator_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (B : Fin m → Fin n → ℝ)
    {p q u L C γ : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) (hu : 0 < u)
    (hL : 0 < L) (hsize : (m:ℝ)+(n:ℝ) ≤ Real.exp L)
    (hband : ∀ i j, B i j ≠ 0 → Real.exp (-2*u) ≤ |B i j|)
    (hsmall : ∀ i j, |B i j| ≤ Real.exp (-u))
    (hrows : ∀ i, ∑ j, |B i j|^(p/(p-1)) ≤ 1)
    (hcols : ∀ j, ∑ i, |B i j|^q ≤ 1)
    (hC : Real.log 5 + 8*(p/(p-1))*u ≤ C*(p/(p-1))*u)
    (hglobal : ∀ (x : Fin n → ℝ) (y : Fin m → ℝ),
      (∑ j, |x j|^p ≤ 1) → (∑ i, |y i|^(q/(q-1)) ≤ 1) →
      (∑ i, ∑ j, (B i j)^2 * (x j)^2 * (y i)^2) ≤ 1/L)
    (hmeanC : ∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) →
      let g := fun w => (∑ i, |∑ j, gaussianMatrix B w i j*x j|^q)^(1/q)
      Integrable g (stdGaussianE (m*n)) ∧ (∫ w, g w ∂stdGaussianE (m*n)) ≤ γ)
    (hmeanR : ∀ y : Fin m → ℝ, (∑ i, |y i|^(q/(q-1)) ≤ 1) →
      let g := fun w => (∑ j, |∑ i, gaussianMatrix B w i j*y i|^(p/(p-1)))^(1/(p/(p-1)))
      Integrable g (stdGaussianE (m*n)) ∧ (∫ w, g w ∂stdGaussianE (m*n)) ≤ γ) :
    let G := fun w => matrixOperator p q (gaussianMatrix B w)
    Integrable G (stdGaussianE (m*n)) ∧
      (∫ w, G w ∂stdGaussianE (m*n)) ≤
      48*((p/(p-1))/(1-q/2))^(1/q) *
        (γ+3*Real.sqrt (1+(C*(p/(p-1))*u+1)*Real.exp (-(1-q/2)*u))) := by
  classical
  intro G
  let t := p/(p-1)
  let v := q/(q-1)
  let θ := 1-q/2
  let R := Real.exp (θ*u/2)
  let E := Real.exp (-θ*u)
  have hp0 : 0 < p := by linarith
  have hq : 1 < q := hp.trans_le hpq
  have hq0 : 0 < q := by linarith
  have hpt : p.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqv : q.HolderConjugate v := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have ht0 := hpt.right_pos
  have hv0 := hqv.right_pos
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hR : 0 < R := Real.exp_pos _
  have hE : 0 < E := Real.exp_pos _
  obtain ⟨_,hρ,_,_,ht2⟩ := mass_conjugate_parameters hpt hqv hpq hq2
  have hρ' : 1/p+1/v ≤ 3/2 := by
    have h1 : 1/p ≤ 1 := (div_le_iff₀ hp0).mpr (by linarith)
    have h2 : 1/2 ≤ 1/q := (le_div_iff₀ hq0).mpr (by linarith)
    have h3 : 1/q+1/v = 1 := by simpa [one_div] using hqv.inv_add_inv_eq_one
    linarith
  have hqt : q ≤ t := by linarith
  have hA : 0 ≤ C*t*u := by
    have hlog : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (8:ℝ)) ht0.le) hu.le]
  have hcol : ∀ j, ((columnSupport B j).card : ℝ) ≤ Real.exp (2*q*u) :=
    fun j => dyadic_nonzero_card (fun i => B i j) q u hq0 (fun i => hband i j) (hcols j)
  have hrow : ∀ i, ((rowSupport B i).card : ℝ) ≤ Real.exp (2*t*u) :=
    fun i => dyadic_nonzero_card (B i) t u ht0 (hband i) (hrows i)
  have hlocal : ∀ j, ∑ i, (B i j)^2 ≤ Real.exp (-2*θ*u) := by
    intro j
    have H := small_entries_column_energy (fun i => B i j) q u hq0 hq2 (fun i => hsmall i j) (hcols j)
    rw [show -(2-q)*u = -2*θ*u by dsimp [θ]; ring] at H
    exact H
  obtain ⟨Nc,hNc⟩ := exists_support_nets (ι := Fin n) hp.le hR
  obtain ⟨Nr,hNr⟩ := exists_support_nets (ι := Fin m) hqv.symm.lt.le hR
  have hNc' := fun S hs => (hNc S hs).2.1
  have hNr' := fun S hs => (hNr S hs).2.1
  have hcoverC := fun S hs => (hNc S hs).2.2
  have hcoverR := fun S hs => (hNr S hs).2.2
  let T := twoSidedNetPairs B Nc Nr
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hNs (j : Fin n) : (Nc {j}).Nonempty := by
    have hz : supportedCappedBall ({j} : Finset (Fin n)) p (R/(({j} : Finset (Fin n)).card:ℝ)) 0 := by
      simp [supportedCappedBall,cappedPowerBall,Real.zero_rpow hp0.ne',hR.le]
    obtain ⟨z,hz,_⟩ := hcoverC {j} (Finset.singleton_nonempty _) 0 hz
    exact ⟨z,hz⟩
  obtain ⟨a,ha⟩ := connectedNetPairs_nonempty (columnNeighbors B) Nc hNs
  letI : Nonempty T := ⟨⟨.inl a,Finset.inl_mem_disjSum.mpr ha⟩⟩
  let M := Fintype.card T
  let e : Fin M ≃ T := (Fintype.equivFin T).symm
  letI : Nonempty (Fin M) := Nonempty.map e.symm inferInstance
  let f := fun j : Fin M => netGaussianTest B p v R (e j).val
  let level := fun j : Fin M => netPairLevel (e j).val
  have hlev (j : Fin M) : 0 < level j := twoSidedNetPairs_level_pos B Nc Nr (e j)
  have hcount (h : ℕ) (hh : 0 < h) :
      ((Finset.univ.filter fun j => level j = h).card : ℝ) ≤ Real.exp (L+(C*t*u)*(h:ℝ)) :=
    twoSidedNetPairs_count B Nc Nr hq0 hqt hu.le hband hrows hcols
      (fun S hs => (hNc S hs).1) (fun S hs => (hNr S hs).1) hsize hC e h hh
  have hf (j : Fin M) : LipschitzWith (levelSigma L E (level j)) (f j) :=
    netGaussianTest_lipschitz B hp0 (hpq.trans_lt hq2) hv0 (mul_nonneg hθ.le hu.le)
      hρ hρ' hglobal hlocal Nc Nr hNc' hNr' (e j)
  have hmeans (j : Fin M) : (∫ w, f j w ∂stdGaussianE (m*n)) ≤ γ :=
    netGaussianTest_mean B hpt hqv hR.le Nc Nr hNc' hNr' hmeanC hmeanR (e j) (hf j).continuous.measurable
  have hnonneg (j : Fin M) (w : GSpace (m*n)) : 0 ≤ f j w :=
    netGaussianTest_nonneg B hp0 hv0 hR.le Nc Nr hNc' hNr' (e j) w
  exact gaussian_level_operator_bound (Nat.mul_pos hm hn) f level hlev hL hA hE
    hp0 hq0 (by positivity : 0 ≤ 48*(t/θ)^(1/q))
    hcount hf hmeans hnonneg (fun i j w => gaussianMatrix B w i j)
    (gaussianMatrix_measurable B)
    (gaussianNet_operator_pointwise B hp hpq hq2 hu hcol hrow Nc Nr hNc' hNr' hcoverC hcoverR e)

#print axioms netGaussianTest_lipschitz
#print axioms massBilinear_le_output
#print axioms netGaussianTest_column_upper
#print axioms netGaussianTest_row_upper
#print axioms gaussianNet_operator_pointwise
#print axioms netGaussianTest_mean
#print axioms gaussian_band_operator_bound
end
end APSS
