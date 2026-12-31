import RosWeightedY
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {n M : ℕ} {K : Type} [NormedField K]
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The unnormalized coordinate p-sum in either scalar field. -/
theorem lp_pow_general (hp : 0 < p.toReal) (x : Fin n → K) :
    RosComplex.lp p x ^ p.toReal = ∑ i, ‖x i‖^p.toReal := by
  unfold RosComplex.lp
  rw [PiLp.norm_eq_sum hp, one_div, Real.rpow_inv_rpow
    (sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) hp.ne']
  rfl

/-- Concatenate the original vector and the sampled linear map. -/
def appendMap (S : (Fin n → K) →ₗ[K] (Fin M → K)) :
    (Fin n → K) →ₗ[K] (Fin (n+M) → K) where
  toFun x := Fin.append x (S x)
  map_add' x y := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_smul' c x := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

theorem lp_append_pow (hp : 0 < p.toReal) (S : (Fin n → K) →ₗ[K] (Fin M → K))
    (x : Fin n → K) :
    RosComplex.lp p (appendMap S x)^p.toReal =
      RosComplex.lp p x^p.toReal + RosComplex.lp p (S x)^p.toReal := by
  rw [lp_pow_general p hp, lp_pow_general p hp, lp_pow_general p hp, Fin.sum_univ_add]
  simp [appendMap]

/-- The numerical passage from an error in p-th powers to norm bounds. -/
theorem pow_error_bounds {p a b u δ : ℝ} (hp : 0 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (h : |u^p-(a^p+b^p)| ≤ δ*(max a b)^p) :
    (1-δ)^(1/p)*(max a b) ≤ u ∧
    u ≤ (2+δ)^(1/p)*(max a b) ∧
    (1-δ)^(1/p)*(a^p+b^p)^(1/p) ≤ u ∧
    u ≤ (1+δ)^(1/p)*(a^p+b^p)^(1/p) := by
  let V := a^p+b^p
  let X := max a b
  have hX : 0 ≤ X := ha.trans (le_max_left _ _)
  have hV : 0 ≤ V := add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
  have hXV : X^p ≤ V := by
    unfold X V
    rcases le_total a b with hh | hh
    · rw [max_eq_right hh]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
    · rw [max_eq_left hh]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
  have hVX : V ≤ 2*X^p := by
    have h1 := Real.rpow_le_rpow ha (le_max_left a b) hp.le
    have h2 := Real.rpow_le_rpow hb (le_max_right a b) hp.le
    unfold V X
    linarith
  change |u^p-V| ≤ δ*X^p at h
  obtain ⟨hl,hh⟩ := abs_le.mp h
  have hxlow : (1-δ)*X^p ≤ u^p := by nlinarith
  have hxup : u^p ≤ (2+δ)*X^p := by nlinarith
  have hylow : (1-δ)*V ≤ u^p := by nlinarith [mul_le_mul_of_nonneg_left hXV hδ]
  have hyup : u^p ≤ (1+δ)*V := by nlinarith [mul_le_mul_of_nonneg_left hXV hδ]
  have hp' : 0 ≤ 1/p := by positivity
  have root (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      (c*d^p)^(1/p) = c^(1/p)*d := by
    rw [Real.mul_rpow hc (Real.rpow_nonneg hd _), ← Real.rpow_mul hd,
      show p*(1/p)=1 by field_simp, Real.rpow_one]
  have uroot : (u^p)^(1/p)=u := by rw [← Real.rpow_mul hu, show p*(1/p)=1 by field_simp, Real.rpow_one]
  have hlow : 0 ≤ 1-δ := by linarith
  have hu1 := Real.rpow_le_rpow (mul_nonneg hlow (Real.rpow_nonneg hX _)) hxlow hp'
  have hu2 := Real.rpow_le_rpow (Real.rpow_nonneg hu _) hxup hp'
  have hu3 := Real.rpow_le_rpow (mul_nonneg hlow hV) hylow hp'
  have hu4 := Real.rpow_le_rpow (Real.rpow_nonneg hu _) hyup hp'
  rw [root _ _ hlow hX, uroot] at hu1
  rw [root _ _ (by linarith) hX, uroot] at hu2
  rw [Real.mul_rpow hlow hV, uroot] at hu3
  rw [Real.mul_rpow (by linarith : 0 ≤ 1+δ) hV, uroot] at hu4
  exact ⟨hu1,hu2,hu3,hu4⟩

/-- A sampling operator with a uniform error in p-th powers yields both
embeddings, with the exact distortion factors needed by Theorem A. -/
theorem sampling_to_embedding (hp : 2 < p.toReal) (w : Fin n → ℝ)
    (S : (Fin n → K) →ₗ[K] (Fin M → K)) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hS : ∀ x, |RosComplex.lp p (S x)^p.toReal -
      (∑ i, (w i * ‖x i‖)^2)^(p.toReal/2)| ≤ δ*(X p w x)^p.toReal) :
    Fits p (K:=K) w (((2+δ)/(1-δ))^(1/p.toReal)) (n+M) ∧
    FitsY p (K:=K) w (((1+δ)/(1-δ))^(1/p.toReal)) (n+M) := by
  have hp0 : 0 < p.toReal := by linarith
  have hd : 0 < 1-δ := by linarith
  let a := (1-δ)^(1/p.toReal)
  have ha : 0 < a := Real.rpow_pos_of_pos hd _
  have hbounds (x : Fin n → K) :
      a*X p w x ≤ RosComplex.lp p (appendMap S x) ∧
      RosComplex.lp p (appendMap S x) ≤ (2+δ)^(1/p.toReal)*X p w x ∧
      a*Y p w x ≤ RosComplex.lp p (appendMap S x) ∧
      RosComplex.lp p (appendMap S x) ≤ (1+δ)^(1/p.toReal)*Y p w x := by
    let A := RosComplex.lp p x
    let B := Real.sqrt (∑ i, (w i*‖x i‖)^2)
    let U := RosComplex.lp p (appendMap S x)
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    have hsum : 0 ≤ ∑ i, (w i*‖x i‖)^2 := sum_nonneg fun _ _ => sq_nonneg _
    have hb : B^p.toReal = (∑ i, (w i*‖x i‖)^2)^(p.toReal/2) := by
      unfold B
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hsum, show (1/2:ℝ)*p.toReal=p.toReal/2 by ring]
    have hx : X p w x = max A B := rfl
    have hy : Y p w x = (A^p.toReal+B^p.toReal)^(1/p.toReal) := by
      unfold Y
      rw [hb]
    have hu : U^p.toReal = A^p.toReal+RosComplex.lp p (S x)^p.toReal := lp_append_pow p hp0 S x
    have he : |U^p.toReal-(A^p.toReal+B^p.toReal)| ≤ δ*(max A B)^p.toReal := by
      rw [hu, show A^p.toReal+RosComplex.lp p (S x)^p.toReal-(A^p.toReal+B^p.toReal) =
        RosComplex.lp p (S x)^p.toReal-B^p.toReal by ring, hb, ← hx]
      exact hS x
    rw [hx,hy]
    exact pow_error_bounds hp0 (norm_nonneg _) hB (norm_nonneg _) hδ hδ1 he
  have hscale (t : ℝ) (ht : 0 ≤ t) :
      a*(t/(1-δ))^(1/p.toReal) = t^(1/p.toReal) := by
    unfold a
    rw [Real.div_rpow ht hd.le]
    field_simp [(Real.rpow_pos_of_pos hd (1/p.toReal)).ne']
  refine ⟨⟨a,ha,appendMap S,?_⟩,⟨a,ha,appendMap S,?_⟩⟩
  · intro x
    rw [hscale _ (by linarith)]
    exact ⟨(hbounds x).1,(hbounds x).2.1⟩
  · intro x
    rw [hscale _ (by linarith)]
    exact ⟨(hbounds x).2.2.1,(hbounds x).2.2.2⟩

#print axioms sampling_to_embedding
#print axioms lp_pow_general
#print axioms lp_append_pow
#print axioms pow_error_bounds
end
end RosWeighted
