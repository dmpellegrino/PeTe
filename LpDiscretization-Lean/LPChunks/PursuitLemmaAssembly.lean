import LPChunks.PursuitMomentClosure

open scoped BigOperators

namespace PTInterlace

/-- Assembly of the quantitative pursuit with all four moment
budgets and the uniform error. The Gram data are the output of
the preceding interlacing construction. -/
theorem pursuit_lemma_assembly
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {M : ℕ} [Nonempty (Fin M)] (G : Fin M → E) (D : Fin M → F)
    (B : Fin M → Fin M → ℝ) (K : E →ₗ[ℝ] F)
    (r P e : ℝ) (hr : 1 < r) (hP : 0 < P)
    (he : 0 < e) (he1 : e ≤ 1) (hP1 : 1 ≤ P)
    (hG : ∀ j, ‖G j‖ ≤ 1)
    (x : momentSublevel (pursuitMomentMap G) (2*r) ((P/e)^(2*r)))
    (hx : ‖(x : E)‖ ≤ 1)
    (hK : ∀ j, K (G j) = D j) (hKx : K (x : E) = 0)
    (hcontract : ∀ z, ‖K z‖ ≤ ‖z‖)
    (hgram : ∀ l j, @inner ℝ E _ (G l) (G j) =
      B l j+2*(@inner ℝ F _ (D l) (D j)))
    (hsym : ∀ l j, B l j = B j l)
    (hrow : ∀ l, (∑ j, |B l j|^r) ≤ P^r)
    (f : Fin M → ℝ)
    (hf : ∀ j, |f j-@inner ℝ E _ (G j) (x : E)| ≤ e) :
    ∃ (n : ℕ) (i : ℕ → Fin M) (c : ℕ → ℝ) (u : F),
      (n : ℝ)*e^2 ≤ 1 ∧
      (∑ k ∈ Finset.range n, (c k)^2) ≤ 1 ∧
      (∑ k ∈ Finset.range n, |c k|) ≤ 1/e ∧
      ‖u‖ ≤ 1 ∧
      (∑ j, |2*(@inner ℝ F _ (D j) u)|^(2*r)) ≤ (4*(P/e))^(2*r) ∧
      ∀ j, |f j-(∑ k ∈ Finset.range n, c k*B j (i k))-
        2*(@inner ℝ F _ (D j) u)| ≤ 5*e/2 := by
  let T : ℝ := P/e
  have hT : 0 < T := div_pos hP he
  have hQ : 2 ≤ 2*r := by linarith
  obtain ⟨n,i,c,beta,u,z,hcount,hsq,hl1,hbeta,hu,hz,hzm,hid⟩ :=
    pursuit_gram_representation G D B K (2*r) T e hQ hT he
      hG x hx hK hKx hcontract hgram
  let v : Fin M → ℝ := fun j => @inner ℝ E _ (G j) (x : E)
  let a : Fin M → ℝ := fun j => ∑ k ∈ Finset.range n, c k*B j (i k)
  let b : Fin M → ℝ := fun j => ∑ l, B j l*beta l
  let d : Fin M → ℝ := fun j => 2*(@inner ℝ F _ (D j) u)
  have hcol : ∀ j, (∑ l, |B l j|^(2*r)) ≤ P^(2*r) := by
    intro j
    have hj : (∑ l, |B l j|^r) ≤ P^r := by
      calc
        (∑ l, |B l j|^r) = ∑ l, |B j l|^r := by
          apply Finset.sum_congr rfl
          intro l _
          rw [hsym l j]
        _ ≤ P^r := hrow j
    exact finite_power_budget_mono (fun l => B l j) r (2*r) P
      (by linarith) (by linarith) hP hj
  have halp : pursuitLp (2*r) a ≤ T := by
    have ha := pursuit_selected_column_budget B (2*r) P (by linarith)
      hP hcol i c n
    exact ha.trans (by
      change P*(∑ k ∈ Finset.range n, |c k|) ≤ P/e
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hl1 hP.le)
  have ha0 : 0 ≤ pursuitLp (2*r) a :=
    Real.rpow_nonneg (Finset.sum_nonneg (fun j _ =>
      Real.rpow_nonneg (abs_nonneg (a j)) _)) _
  have ha := Real.rpow_le_rpow ha0 halp (by linarith : 0 ≤ 2*r)
  rw [pursuit_lp_power (2*r) (by linarith) a] at ha
  have hA : 0 < 1/(2*T) := by positivity
  have hPT : P*(1/(2*T)) = e/2 := by
    dsimp [T]
    field_simp [ne_of_gt hP, ne_of_gt he]
    ring
  have heT : e/2 ≤ T := by
    change e/2 ≤ P/e
    apply (le_div_iff₀ he).2
    have hm := mul_nonneg (sub_nonneg.mpr he1) he.le
    nlinarith only [hm,he1,hP1]
  have hb := pursuit_matrix_normal_budget B r P (1/(2*T))
    hr hP hA hsym hrow beta hbeta
  rw [hPT] at hb
  have hb' : (∑ j, |b j|^(2*r)) ≤ T^(2*r) :=
    hb.trans (Real.rpow_le_rpow (by positivity) heT (by linarith))
  have hv : (∑ j, |v j|^(2*r)) ≤ T^(2*r) := x.property
  have hd := pursuit_next_moment v a z b d (2*r) T (by linarith)
    hT hv ha hzm hb' hid
  refine ⟨n,i,c,u,hcount,hsq,hl1,hu,hd,?_⟩
  intro j
  have hpt := pursuit_normal_pointwise B r P (1/(2*T)) hr hP hA hrow beta hbeta j
  rw [hPT] at hpt
  exact pursuit_final_error (f j) (v j) (a j) (d j) (z j) (b j) e
    (hf j) (hz j) hpt (hid j)

#print axioms pursuit_lemma_assembly

end PTInterlace

