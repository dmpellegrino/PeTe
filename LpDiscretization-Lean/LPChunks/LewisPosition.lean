import LPChunks.LewisMinimum

namespace PTLewis

open scoped RealInnerProductSpace
open Filter Topology

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def lewisStretch (y : E) (t : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (innerSL ℝ y).smulRight (t • y)

theorem lewis_stretch_det (y : E) (t : ℝ) :
    (lewisStretch y t).det = 1 + t*‖y‖^2 := by
  classical
  let b := Module.finBasis ℝ E
  let u := fun i => b.repr (t • y) i
  let v := fun i => ⟪y,b i⟫
  let A := (lewisStretch y t).toLinearMap
  have he : LinearMap.toMatrix b b A =
      1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.repr (b j + ⟪y,b j⟫ • (t • y)) i = _
    simp [map_add,map_smul,Matrix.mul_apply,Matrix.one_apply,u,v,
      Finsupp.single_apply,eq_comm,mul_comm]
  change LinearMap.det A = _
  rw [← LinearMap.det_toMatrix b,he,Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hv : v ⬝ᵥ u = ⟪y,t • y⟫ := by
    conv_rhs => rw [← b.sum_repr (t • y),inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_right,mul_comm]
  rw [hv,real_inner_smul_right,real_inner_self_eq_norm_sq]

omit [FiniteDimensional ℝ E] in
theorem lewis_stretch_norm (x y : E) (t : ℝ) :
    ‖lewisStretch y t x‖^2 = ‖x‖^2 + (2*t+t^2*‖y‖^2)*⟪x,y⟫^2 := by
  change ‖x + ⟪y,x⟫ • (t • y)‖^2 = _
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm y x]
  ring

theorem lewis_stretch_parameter (t u : ℝ) (h : 0 < 1+t*u) :
    let d := Real.sqrt (1+t*u)
    let s := t/(1+d)
    1+s*u = d ∧ 2*s+s^2*u = t := by
  intro d s
  have hd : 0 < d := Real.sqrt_pos.mpr h
  have hsq : d^2 = 1+t*u := Real.sq_sqrt h.le
  have h1 : 1+s*u = d := by
    unfold s
    field_simp
    nlinarith only [hsq]
  refine ⟨h1,?_⟩
  calc
    _ = s*(1+(1+s*u)) := by ring
    _ = t := by rw [h1]; exact div_mul_cancel₀ _ (by positivity : 1+d ≠ 0)

#print axioms lewis_stretch_det
#print axioms lewis_stretch_norm
#print axioms lewis_stretch_parameter


variable [Nontrivial E]

theorem lewis_minimizer_variation (a : I → E) (p : ℝ) (T : E →L[ℝ] E)
    (hT : T.det = 1)
    (hm : ∀ S : E →L[ℝ] E, S.det = 1 → lewisEnergy a p T ≤ lewisEnergy a p S)
    (y : E) :
    IsLocalMin (lewisVariation (fun i => T (a i)) p (Module.finrank ℝ E) y) 0 := by
  let r := (Module.finrank ℝ E : ℝ)
  have hr : 0 < r := by unfold r; exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hpw (x : ℝ) (hx : 0 ≤ x) : (x^2)^(p/2) = x^p := by
    rw [← Real.rpow_natCast_mul hx]
    norm_num
    rw [show 2*(p/2) = p by ring]
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1+t*‖y‖^2 :=
    (show Continuous (fun t : ℝ => 1+t*‖y‖^2) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp))
  filter_upwards [hnear] with t ht
  let d := Real.sqrt (1+t*‖y‖^2)
  let s := t/(1+d)
  let c := d ^ (-1/r)
  have hd : 0 < d := Real.sqrt_pos.mpr ht
  have hc : 0 < c := Real.rpow_pos_of_pos hd _
  have hs : 1+s*‖y‖^2 = d ∧ 2*s+s^2*‖y‖^2 = t :=
    lewis_stretch_parameter t _ ht
  let S := c • (lewisStretch y s).comp T
  have hdet : S.det = 1 := by
    change LinearMap.det (c • (lewisStretch y s).toLinearMap.comp T.toLinearMap) = 1
    rw [LinearMap.det_smul,LinearMap.det_comp]
    change c ^ Module.finrank ℝ E * ((lewisStretch y s).det * T.det) = 1
    rw [hT,mul_one,lewis_stretch_det,hs.1,← Real.rpow_natCast]
    change (d^(-1/r))^r * d = 1
    rw [← Real.rpow_mul hd.le,div_mul_cancel₀ _ hr.ne',Real.rpow_neg_one,inv_mul_cancel₀ hd.ne']
  have hcp : c^p = (1+t*‖y‖^2)^(-(p/2)/r) := by
    unfold c d
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul ht.le,← Real.rpow_mul ht.le]
    congr 1
    ring
  change lewisVariation _ _ _ _ 0 ≤ lewisVariation _ _ _ _ t
  have h0 : lewisVariation (fun i => T (a i)) p r y 0 = lewisEnergy a p T := by
    simp only [lewisVariation,lewisEnergy,zero_mul,add_zero,Real.one_rpow,one_mul,
      hpw _ (norm_nonneg _)]
  rw [h0]
  refine (hm S hdet).trans_eq ?_
  unfold lewisVariation lewisEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖c • lewisStretch y s (T (a i))‖^p =
    (1+t*‖y‖^2)^(-(p/2)/r) * (‖T (a i)‖^2 + t*⟪T (a i),y⟫^2)^(p/2)
  rw [norm_smul,Real.norm_of_nonneg hc.le,Real.mul_rpow hc.le (norm_nonneg _),hcp,
    ← hpw _ (norm_nonneg (lewisStretch y s (T (a i)))),lewis_stretch_norm,hs.2]

/-- Lewis position for every real spanning family. Zero rows are permitted. -/
theorem lewis_position (a : I → E) (p : ℝ) (hp : 2 < p)
    (ha : Submodule.span ℝ (Set.range a) = ⊤) :
    ∃ T : E →L[ℝ] E, T.det = 1 ∧ 0 < lewisEnergy a p T ∧
      (∀ y, ∑ i, ‖T (a i)‖^(p-2)*⟪T (a i),y⟫^2 =
        lewisEnergy a p T / (Module.finrank ℝ E : ℝ) * ‖y‖^2) ∧
      ∀ y, (∑ i, |⟪T (a i),y⟫|^p) ≤
        lewisEnergy a p T / (Module.finrank ℝ E : ℝ)^(p/2) → ‖y‖ ≤ 1 := by
  obtain ⟨T,hT,hB,hm⟩ := lewis_minimum a p (by linarith) ha
  have hv := lewis_minimizer_variation a p T hT hm
  refine ⟨T,hT,hB,fun y => lewis_variation_isotropy _ _ _ hp y (hv y),?_⟩
  intro y hy
  exact lewis_sublevel_norm _ _ _ hp
    (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)) y (hv y) hB hy

#print axioms lewis_minimizer_variation
#print axioms lewis_position

end PTLewis

