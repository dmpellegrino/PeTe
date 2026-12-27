import LPChunks.PartialColoringWalk
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open scoped BigOperators

namespace PTColoring

/-- The horizon and step size can be chosen with exactly six units
of quadratic time and with no overshoot of a freezing margin. -/
theorem lm_choose_horizon (M : ℕ) (delta : ℝ)
    (hd : 0 < delta) :
    ∃ (n : ℕ) (gamma : ℝ), 0 ≤ gamma ∧
      gamma*Real.sqrt (M : ℝ) ≤ delta ∧
      6 ≤ (n : ℝ)*gamma^2 ∧ (n : ℝ)*gamma^2 ≤ 7 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (6*(M : ℝ)/delta^2)
  have hn0 : 0 < (n : ℝ) :=
    lt_of_le_of_lt (by positivity : 0 ≤ 6*(M : ℝ)/delta^2) hn
  let gamma := Real.sqrt (6/(n : ℝ))
  have hg : 0 ≤ gamma := Real.sqrt_nonneg _
  have hg2 : gamma^2 = 6/(n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have htime : (n : ℝ)*gamma^2 = 6 := by
    rw [hg2]
    field_simp [ne_of_gt hn0]
  have hnD := (div_lt_iff₀ (show 0 < delta^2 by positivity)).1 hn
  have hsq : gamma^2*(M : ℝ) ≤ delta^2 := by
    rw [hg2, show 6/(n:ℝ)*(M:ℝ) = (6*(M:ℝ))/(n:ℝ) by ring]
    apply (div_le_iff₀ hn0).2
    nlinarith only [hnD]
  have hs : (gamma*Real.sqrt (M : ℝ))^2 ≤ delta^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (M : ℝ))]
    exact hsq
  have hsize : gamma*Real.sqrt (M : ℝ) ≤ delta := by
    by_contra h
    have hgt := lt_of_not_ge h
    have hprod := mul_pos (sub_pos.mpr hgt)
      (add_pos_of_nonneg_of_pos (mul_nonneg hg (Real.sqrt_nonneg (M : ℝ))) hd)
    nlinarith only [hs,hprod]
  exact ⟨n,gamma,hg,hsize,by rw [htime],by rw [htime]; norm_num⟩

/-- Parseval gives the elementary box-energy bound used in the
finite walk: every coordinate of a feasible point has modulus
at most one. -/
theorem lm_coordinate_box_energy {E J : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype J]
    (b : OrthonormalBasis J ℝ E) (x : E)
    (hx : ∀ i, |@inner ℝ E _ x (b i)| ≤ 1) :
    ‖x‖^2 ≤ (Fintype.card J : ℝ) := by
  rw [← b.sum_sq_norm_inner x]
  calc
    _ ≤ ∑ i : J, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs, real_inner_comm x (b i)]
      have hi := hx i
      have hn := abs_nonneg (@inner ℝ E _ x (b i))
      nlinarith only [hi,hn,mul_nonneg hn (sub_nonneg.mpr hi)]
    _ = _ := by simp

#print axioms lm_choose_horizon
#print axioms lm_coordinate_box_energy


/-- Finite Lovett–Meka, with the manuscript's denominator 16.
The normalization of a zero vector is deliberately defined as zero.
No existence of a walk or coloring is assumed. -/
theorem lovett_meka_finite {I : Type*} (M : ℕ) (S : Finset I)
    (v : I → EuclideanSpace ℝ (Fin M)) (lam : I → ℝ)
    (hlam : ∀ j ∈ S, 0 ≤ lam j)
    (hbudget : (∑ j ∈ S, Real.exp (-(lam j)^2/16)) ≤ (M : ℝ)/16) :
    ∃ x : Fin M → ℝ, (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧
      x ∈ saturated M ∧
      ∀ j ∈ S, |∑ i : Fin M, x i*v j i| ≤ lam j*‖v j‖ := by
  classical
  apply finite_coloring_exact_of_approx M S (fun j i => v j i) (fun j => lam j*‖v j‖)
  intro d hd
  by_cases hM : M = 0
  · subst M
    refine ⟨fun _ => 0, fun _ => by norm_num, ⟨∅, by simp, by simp⟩, ?_⟩
    intro j hj
    simpa using mul_nonneg (hlam j hj) (norm_nonneg (v j))
  let E := EuclideanSpace ℝ (Fin M)
  let b : OrthonormalBasis (Fin M) ℝ E := EuclideanSpace.basisFun (Fin M) ℝ
  let C : Finset (Sum (Fin M) I) := Finset.univ.image Sum.inl
  let D : Finset (Sum (Fin M) I) := S.image Sum.inr
  let u : Sum (Fin M) I → E := Sum.elim b (fun j => ‖v j‖⁻¹ • v j)
  let a : Sum (Fin M) I → ℝ := Sum.elim (fun _ => 1) lam
  let delta := min d (1/16 : ℝ)
  have hdelta : 0 < delta := lt_min_iff.mpr ⟨hd,by norm_num⟩
  obtain ⟨n,gamma,hg,hsize,htime⟩ := lm_choose_horizon M delta hdelta
  have hdim : Module.finrank ℝ E = M := finrank_euclideanSpace_fin
  have hdis : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,_,hj'⟩ := Finset.mem_image.mp hj
    cases hj'
  have hnorm : ∀ i ∈ C ∪ D, ‖u i‖ ≤ 1 := by
    intro i _
    cases i with
    | inl k => simp [u,b.norm_eq_one]
    | inr j =>
      change ‖‖v j‖⁻¹ • v j‖ ≤ 1
      by_cases hz : ‖v j‖ = 0
      · simp [hz]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hz]
  have hbound : ∀ i ∈ C ∪ D, 0 ≤ a i := by
    intro i hi
    cases i with
    | inl k => norm_num [a]
    | inr j =>
      change 0 ≤ lam j
      apply hlam j
      rcases Finset.mem_union.mp hi with hc | hd'
      · obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hc
        cases hk
      · obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hd'
        cases he
        exact hk
  have hbox : ∀ x : E, (∀ i ∈ C, |@inner ℝ E _ x (u i)| ≤ a i) →
      ‖x‖^2 ≤ (Module.finrank ℝ E : ℝ) := by
    intro x hx
    have h : ‖x‖^2 ≤ (Fintype.card (Fin M) : ℝ) :=
      lm_coordinate_box_energy b x (fun i =>
        hx (Sum.inl i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    simpa only [Fintype.card_fin, hdim] using h
  have hsum : (∑ i ∈ D, Real.exp (-(a i)^2/16)) ≤
      (Module.finrank ℝ E : ℝ)/16 := by
    rw [hdim]
    change (∑ i ∈ S.image Sum.inr, Real.exp (-(a i)^2/16)) ≤ _
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    exact hbudget
  obtain ⟨x,hfeas,hcard⟩ := lm_finite_group_coloring C D u a delta gamma n hdis
    (by rw [hdim]; exact Nat.pos_of_ne_zero hM)
    ⟨hdelta.le,min_le_right _ _⟩ hg (by rwa [hdim]) htime hnorm hbound hbox hsum
  have hcoord (i : Fin M) : @inner ℝ E _ x (b i) = x i := by
    change @inner ℝ E _ x (EuclideanSpace.basisFun (Fin M) ℝ i) = x i
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    simp
  have hc : ∀ i : Fin M, |x i| ≤ 1 := by
    intro i
    have hi := hfeas (Sum.inl i) (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    change |@inner ℝ E _ x (b i)| ≤ 1 at hi
    rwa [hcoord] at hi
  let A : Finset (Fin M) := Finset.univ.filter (fun i => 1-delta ≤ |x i|)
  have hA : lmActive C u a delta x = A.image Sum.inl := by
    ext j
    cases j with
    | inl i => simp [lm_active_membership,C,A,u,a,hcoord]
    | inr i => simp [lm_active_membership,C,A]
  rw [hA,Finset.card_image_of_injective _ Sum.inl_injective,hdim] at hcard
  refine ⟨fun i => x i, fun i => abs_le.mp (hc i), ⟨A,hcard,?_⟩,?_⟩
  · intro i hi
    have ha := (Finset.mem_filter.mp hi).2
    linarith only [ha,min_le_left d (1/16:ℝ)]
  · intro j hj
    have h := hfeas (Sum.inr j) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j,hj,rfl⟩))
    change |@inner ℝ E _ x (‖v j‖⁻¹ • v j)| ≤ lam j at h
    have hinner : @inner ℝ E _ x (v j) = ∑ i : Fin M, x i*v j i := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp [RCLike.inner_apply, mul_comm]
    rw [← hinner]
    by_cases hz : ‖v j‖ = 0
    · have hz' := norm_eq_zero.mp hz
      simp [hz']
    · rw [real_inner_smul_right, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_eq_div] at h
      exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp h

#print axioms lovett_meka_finite

end PTColoring

