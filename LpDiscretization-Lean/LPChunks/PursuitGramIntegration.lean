import LPChunks.PursuitRepresentation

open scoped BigOperators

namespace PTInterlace

/-- The mixed Gram decomposition gives the exact scalar identity
on the retained labels. K represents the second Euclidean coordinate;
its values on the rows are D, and the initial second coordinate is zero. -/
theorem pursuit_gram_split
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {M : ℕ} (G : Fin M → E) (D : Fin M → F)
    (B : Fin M → Fin M → ℝ) (K : E →ₗ[ℝ] F)
    (x y : E) (i : ℕ → Fin M) (c : ℕ → ℝ)
    (beta : Fin M → ℝ) (n : ℕ)
    (hK : ∀ j, K (G j) = D j) (hKx : K x = 0)
    (hgram : ∀ l j, @inner ℝ E _ (G l) (G j) =
      B l j + 2*(@inner ℝ F _ (D l) (D j)))
    (hrec : x-y = (∑ k ∈ Finset.range n, c k • G (i k)) +
      ∑ j, beta j • G j) (l : Fin M) :
    @inner ℝ E _ (G l) x =
      (∑ k ∈ Finset.range n, c k*B l (i k)) +
      2*(@inner ℝ F _ (D l) (-K y)) +
      @inner ℝ E _ (G l) y + ∑ j, B l j*beta j := by
  have hk := congrArg (fun z : E => K z) hrec
  simp only [map_sub, map_add, map_sum, map_smul, hKx, zero_sub, hK] at hk
  have hd := congrArg (fun z : F => @inner ℝ F _ (D l) z) hk
  simp only [inner_add_right, inner_sum, real_inner_smul_right] at hd
  have hcoord := pursuit_gram_coordinates G x y i c beta n hrec l
  have hs1 :
      (∑ k ∈ Finset.range n, c k * @inner ℝ E _ (G l) (G (i k))) =
      (∑ k ∈ Finset.range n, c k*B l (i k)) +
        2*(∑ k ∈ Finset.range n, c k*@inner ℝ F _ (D l) (D (i k))) := by
    calc
      _ = ∑ k ∈ Finset.range n,
          (c k*B l (i k)+2*(c k*@inner ℝ F _ (D l) (D (i k)))) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hgram]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs2 :
      (∑ j, beta j * @inner ℝ E _ (G l) (G j)) =
      (∑ j, B l j*beta j) +
        2*(∑ j, beta j*@inner ℝ F _ (D l) (D j)) := by
    calc
      _ = ∑ j, (B l j*beta j+2*(beta j*@inner ℝ F _ (D l) (D j))) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hgram]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hs1,hs2] at hcoord
  linarith only [hcoord,hd]

/-- Quantitative Gram representation from a single actual pursuit,
including the norm of the new test vector. No trajectory or
coefficient budget is postulated separately. -/
theorem pursuit_gram_representation
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {M : ℕ} [Nonempty (Fin M)] (G : Fin M → E) (D : Fin M → F)
    (B : Fin M → Fin M → ℝ) (K : E →ₗ[ℝ] F)
    (Q R e : ℝ) (hQ : 2 ≤ Q) (hR : 0 < R) (he : 0 < e)
    (hG : ∀ j, ‖G j‖ ≤ 1)
    (x : momentSublevel (pursuitMomentMap G) Q (R^Q))
    (hx : ‖(x : E)‖ ≤ 1) (hK : ∀ j, K (G j) = D j)
    (hKx : K (x : E) = 0) (hcontract : ∀ z, ‖K z‖ ≤ ‖z‖)
    (hgram : ∀ l j, @inner ℝ E _ (G l) (G j) =
      B l j+2*(@inner ℝ F _ (D l) (D j))) :
    ∃ (n : ℕ) (i : ℕ → Fin M) (c : ℕ → ℝ)
      (beta : Fin M → ℝ) (u : F) (z : Fin M → ℝ),
      (n : ℝ)*e^2 ≤ 1 ∧
      (∑ k ∈ Finset.range n, (c k)^2) ≤ 1 ∧
      (∑ k ∈ Finset.range n, |c k|) ≤ 1/e ∧
      pursuitDualCost Q beta ≤ 1/(2*R) ∧ ‖u‖ ≤ 1 ∧
      (∀ j, |z j| ≤ e) ∧ (∑ j, |z j|^Q) ≤ R^Q ∧
      ∀ l, @inner ℝ E _ (G l) (x : E) =
        (∑ k ∈ Finset.range n, c k*B l (i k)) +
        2*(@inner ℝ F _ (D l) u) + z l + ∑ j, B l j*beta j := by
  obtain ⟨n,y,i,c,beta,hy,hyn,hcount,hsq,hl1,hbeta,hrec⟩ :=
    pursuit_representation G Q R e hQ hR he hG x hx
  let u : F := -K (y : E)
  let z : Fin M → ℝ := fun j => @inner ℝ E _ (G j) (y : E)
  have hu : ‖u‖ ≤ 1 := by
    dsimp [u]
    rw [norm_neg]
    exact (hcontract (y : E)).trans hyn
  have hz : ∀ j, |z j| ≤ e := by
    intro j
    dsimp [z]
    rw [real_inner_comm (y : E) (G j)]
    exact hy j
  have hzm : (∑ j, |z j|^Q) ≤ R^Q := y.property
  refine ⟨n,i,c,beta,u,z,hcount,hsq,hl1,hbeta,hu,hz,hzm,?_⟩
  intro l
  exact pursuit_gram_split G D B K (x : E) (y : E) i c beta n hK hKx hgram hrec l

#print axioms pursuit_gram_split
#print axioms pursuit_gram_representation

end PTInterlace

