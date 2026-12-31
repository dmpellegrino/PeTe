import RosWeightedFrameSignMatrix
open Finset
namespace RosWeighted
noncomputable section

theorem frame_unit_good (p D : ℝ) (hp : 2 < p) (hD : 0 ≤ D) {k L : ℕ}
    (ω : Fin L → (Fin k → Bool)) (x : EuclideanSpace ℝ (Fin k))
    (hx : ‖x‖ = 1) (hL : 0 < L)
    (hlo : (L:ℝ)/4 ≤ ∑ s, RosKh.S (fun i => x i) (ω s)^2)
    (hhi : (∑ s, RosKh.S (fun i => x i) (ω s)^2) ≤ 4*(L:ℝ))
    (hP : (∑ s, |RosKh.S (fun i => x i) (ω s)|^p) ≤ D*(L:ℝ)) :
    (1/2)*‖x‖ ≤ ‖frameSignMatrix ω x‖/Real.sqrt L ∧ ‖frameSignMatrix ω x‖/Real.sqrt L ≤ 2 ∧
      ((∑ i, ‖frameSignMatrix ω x i‖^p)/(L:ℝ))^(1/p) ≤ D^(1/p) := by
  have hLp : 0 < (L:ℝ) := by exact_mod_cast hL
  have hs : 0 < Real.sqrt (L:ℝ) := Real.sqrt_pos.2 hLp
  have hN : ‖frameSignMatrix ω x‖^2 = ∑ s, RosKh.S (fun i => x i) (ω s)^2 := by
    rw [euclidean_norm_sq]
    simp [frameSignMatrix_apply,Real.norm_eq_abs,sq_abs]
  rw [← hN] at hlo hhi
  have hs2 := Real.sq_sqrt hLp.le
  refine ⟨?_,?_,?_⟩
  · rw [hx,mul_one,le_div_iff₀ hs]
    have hh : ((1/2:ℝ)*Real.sqrt L)^2 ≤ ‖frameSignMatrix ω x‖^2 := by
      rw [mul_pow,hs2]; linarith
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 hh
  · rw [div_le_iff₀ hs]
    have hh : ‖frameSignMatrix ω x‖^2 ≤ (2*Real.sqrt L)^2 := by
      rw [mul_pow,hs2]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hh
  · simp only [frameSignMatrix_apply,Real.norm_eq_abs]
    apply Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hLp).2 hP) (by positivity)

/-- Pointwise probability bound with all three tests, for all vectors of the unit ball. -/
theorem frame_sign_pointwise (p : ℝ) (hp : 2 < p) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ (k L : ℕ) (hL : 0 < L)
      (u : EuclideanSpace ℝ (Fin k)), ‖u‖ ≤ 1 →
      RosUnion.mass (framePointBad p (D^(1/p)) (frameSignMatrix (k:=k) (L:=L)) u) ≤
          Real.exp (-(L:ℝ)/4) + Real.exp (-(L:ℝ)/64) + Real.exp (-c*(L:ℝ)^(2/p)) := by
  classical
  obtain ⟨D,c,hD,hc,hpconc⟩ := frame_rademacher_p_upper p hp
  refine ⟨D,c,hD,hc,?_⟩
  intro k L hL u hu
  let B := D^(1/p)
  have hB : 0 ≤ B := Real.rpow_nonneg hD.le _
  by_cases hz : u=0
  · have he : framePointBad p B (frameSignMatrix (k:=k) (L:=L)) u = ∅ := by
      ext ω
      simp only [framePointBad,mem_filter,mem_univ,true_and,not_mem_empty]
      subst u
      simp [Real.zero_rpow (by linarith : p ≠ 0),Real.zero_rpow (inv_ne_zero (by linarith : p ≠ 0)),hB]
    rw [he,RosUnion.mass,card_empty,Nat.cast_zero,zero_div]
    positivity
  let x := ‖u‖⁻¹ • u
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hz
  have hx : ‖x‖ = 1 := by
    dsimp [x]; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  have hux : u = ‖u‖ • x := by
    dsimp [x]; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  have hsumeq : ∑ i, (x i)^2 = 1 := by
    have hh := euclidean_norm_sq x
    rw [hx,one_pow] at hh
    simpa [Real.norm_eq_abs,sq_abs] using hh.symm
  let A := univ.filter fun ω : Fin L → (Fin k → Bool) =>
    4*(L:ℝ) ≤ ∑ s, RosKh.S (fun i => x i) (ω s)^2
  let E := univ.filter fun ω : Fin L → (Fin k → Bool) =>
    (∑ s, RosKh.S (fun i => x i) (ω s)^2) ≤ (L:ℝ)/4
  let C := univ.filter fun ω : Fin L → (Fin k → Bool) =>
    D*(L:ℝ) ≤ ∑ s, |RosKh.S (fun i => x i) (ω s)|^p
  have hsub : framePointBad p B (frameSignMatrix (k:=k) (L:=L)) u ⊆ A ∪ E ∪ C := by
    intro ω hω
    by_contra hbad
    simp only [mem_union,not_or,A,E,C,mem_filter,mem_univ,true_and,not_le] at hbad
    have hg := frame_unit_good p D hp hD.le ω x hx hL hbad.1.2.le hbad.1.1.le hbad.2.le
    have hh := frame_sign_good_scale p B hp hB ω u hu hL (by
      intro y hy hxy
      have he : y = x := by
        have hh := congrArg (fun z : EuclideanSpace ℝ (Fin k) => ‖u‖⁻¹ • z) (hxy.symm.trans hux)
        simpa only [smul_smul,inv_mul_cancel₀ hn.ne',one_smul] using hh
      subst y
      exact hg)
    exact (mem_filter.mp hω).2 hh
  have hm : RosUnion.mass (framePointBad p B (frameSignMatrix (k:=k) (L:=L)) u) ≤
      RosUnion.mass (A ∪ E ∪ C) := div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (Nat.cast_nonneg _)
  have hu' : RosUnion.mass (A ∪ E ∪ C) ≤ RosUnion.mass A + RosUnion.mass E + RosUnion.mass C := by
    unfold RosUnion.mass
    rw [← add_div,← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (card_union_le (A ∪ E) C).trans (Nat.add_le_add_right (card_union_le A E) _)
  exact hm.trans (hu'.trans (add_le_add (add_le_add (frame_rademacher_square_upper hL _ hsumeq.le)
    (frame_rademacher_square_lower hL _ hsumeq)) (hpconc k L hL _ hsumeq.le)))

#print axioms frame_sign_pointwise
end
end RosWeighted
