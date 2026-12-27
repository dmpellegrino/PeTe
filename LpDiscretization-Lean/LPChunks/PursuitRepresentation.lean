import LPChunks.PursuitReconstruction

open scoped BigOperators

namespace PTInterlace

/-- The quantitative pursuit representation for a feasible unit
vector, with its actual ordered occurrences and an accumulated
normal coefficient vector. All bounds refer to the same trajectory. -/
theorem pursuit_representation {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : ℕ} [Nonempty (Fin M)] (G : Fin M → E) (Q R e : ℝ)
    (hQ : 2 ≤ Q) (hR : 0 < R) (he : 0 < e)
    (hG : ∀ j, ‖G j‖ ≤ 1)
    (x : momentSublevel (pursuitMomentMap G) Q (R^Q))
    (hx : ‖(x : E)‖ ≤ 1) :
    ∃ (n : ℕ) (y : momentSublevel (pursuitMomentMap G) Q (R^Q))
      (i : ℕ → Fin M) (c : ℕ → ℝ) (beta : Fin M → ℝ),
      (∀ j, |@inner ℝ E _ (y : E) (G j)| ≤ e) ∧
      ‖(y : E)‖ ≤ 1 ∧
      (n : ℝ)*e^2 ≤ 1 ∧
      (∑ k ∈ Finset.range n, (c k)^2) ≤ 1 ∧
      (∑ k ∈ Finset.range n, |c k|) ≤ 1/e ∧
      pursuitDualCost Q beta ≤ 1/(2*R) ∧
      (x : E)-(y : E) =
        (∑ k ∈ Finset.range n, c k • G (i k)) +
        ∑ j, beta j • G j := by
  obtain ⟨n,y,hchain,hy,henergy⟩ :=
    pursuit_complete_terminates G Q R e hQ hR he hG x
  obtain ⟨z,i,b,h0,hn,hlarge,hstep,hbudget⟩ :=
    pursuit_chain_joint_budget (momentSublevel (pursuitMomentMap G) Q (R^Q))
      G (pursuitDualCost Q) e R n x y hG hchain
  let c : ℕ → ℝ := fun k => @inner ℝ E _ (z k : E) (G (i k))
  let beta : Fin M → ℝ := ∑ k ∈ Finset.range n, b k
  have hx2 : ‖(x : E)‖^2 ≤ 1 := by
    have h := mul_nonneg (sub_nonneg.mpr hx)
      (add_nonneg (norm_nonneg (x : E)) (zero_le_one : (0:ℝ) ≤ 1))
    nlinarith only [h]
  have hbnonneg : ∀ k, 0 ≤ pursuitDualCost Q (b k) := by
    intro k
    exact Real.rpow_nonneg
      (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg (b k j)) _)) _
  have hb : (∑ k ∈ Finset.range n, (c k)^2) +
      2*R*(∑ k ∈ Finset.range n, pursuitDualCost Q (b k)) +
      ‖(y : E)‖^2 ≤ 1 := hbudget.trans hx2
  obtain ⟨hcount,hl1,hnormal⟩ := pursuit_separate_budgets
    c (fun k => pursuitDualCost Q (b k)) R e (‖(y : E)‖^2) n
    hR he (sq_nonneg _) hbnonneg hlarge hb
  have hsq : (∑ k ∈ Finset.range n, (c k)^2) ≤ 1 := by
    have hnrm : 0 ≤ 2*R*(∑ k ∈ Finset.range n, pursuitDualCost Q (b k)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hbnonneg k)
    linarith only [hb,hnrm,sq_nonneg ‖(y : E)‖]
  have hbeta : pursuitDualCost Q beta ≤ 1/(2*R) :=
    pursuit_dual_sum_budget Q R hQ b n hnormal
  have hrec := pursuit_list_reconstruction G (fun k => (z k : E)) i c b n hstep
  rw [pursuit_normal_sum_synthesis G b n] at hrec
  have hfinal : (x : E)-(y : E) =
      (∑ k ∈ Finset.range n, c k • G (i k)) + ∑ j, beta j • G j := by
    simpa only [h0, hn, beta, Finset.sum_apply] using hrec
  have hnn : 0 ≤ (n : ℝ)*e^2 := by positivity
  have hy2 : ‖(y : E)‖^2 ≤ 1 := by linarith only [henergy,hx2,hnn]
  have hyn : ‖(y : E)‖ ≤ 1 := by
    nlinarith only [hy2, norm_nonneg (y : E)]
  exact ⟨n,y,i,c,beta,hy,hyn,hcount,hsq,hl1,hbeta,hfinal⟩

/-- Coordinate form of the representation, suitable for the
Gram matrix decomposition in Section 3. -/
theorem pursuit_gram_coordinates {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : ℕ}
    (G : Fin M → E) (x y : E) (i : ℕ → Fin M)
    (c : ℕ → ℝ) (beta : Fin M → ℝ) (n : ℕ)
    (h : x-y = (∑ k ∈ Finset.range n, c k • G (i k)) +
      ∑ j, beta j • G j) (l : Fin M) :
    @inner ℝ E _ (G l) x =
      @inner ℝ E _ (G l) y +
      (∑ k ∈ Finset.range n, c k * @inner ℝ E _ (G l) (G (i k))) +
      ∑ j, beta j * @inner ℝ E _ (G l) (G j) := by
  have hh := congrArg (fun z : E => @inner ℝ E _ (G l) z) h
  simp only [inner_sub_right, inner_add_right, inner_sum, real_inner_smul_right] at hh
  linarith only [hh]

#print axioms pursuit_representation
#print axioms pursuit_gram_coordinates

end PTInterlace

