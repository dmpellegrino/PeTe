import LPChunks.LewisVariation

namespace PTLewis

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

noncomputable def lewisEnergy (a : I → E) (p : ℝ) (T : E →L[ℝ] E) :=
  ∑ i, ‖T (a i)‖^p

theorem lewis_minimum (a : I → E) (p : ℝ) (hp : 0 < p)
    (ha : Submodule.span ℝ (Set.range a) = ⊤) :
    ∃ T : E →L[ℝ] E, T.det = 1 ∧ 0 < lewisEnergy a p T ∧
      ∀ S : E →L[ℝ] E, S.det = 1 → lewisEnergy a p T ≤ lewisEnergy a p S := by
  classical
  let F := lewisEnergy a p
  let idE := ContinuousLinearMap.id ℝ E
  have hId : idE.det = 1 := LinearMap.det_id
  have hnorm : ‖idE‖ = 1 := ContinuousLinearMap.norm_id
  have hF : Continuous F := by
    unfold F lewisEnergy
    apply continuous_finset_sum
    intro i _
    exact (Real.continuous_rpow_const hp.le).comp
      (show Continuous (fun T : E →L[ℝ] E => ‖T (a i)‖) by fun_prop)
  have hpos (T : E →L[ℝ] E) (ht : T ≠ 0) : 0 < F T := by
    have hex : ∃ i, T (a i) ≠ 0 := by
      by_contra! hn
      apply ht
      ext x
      have hker : Submodule.span ℝ (Set.range a) ≤ LinearMap.ker T.toLinearMap := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact hn i
      rw [ha] at hker
      exact hker (Submodule.mem_top)
    obtain ⟨i,hi⟩ := hex
    exact Finset.sum_pos' (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      ⟨i,Finset.mem_univ _,Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _⟩
  have hunit : idE ∈ Metric.sphere (0 : E →L[ℝ] E) 1 := by
    simpa [Metric.mem_sphere] using hnorm
  obtain ⟨T,hT,hmin⟩ := (isCompact_sphere (0 : E →L[ℝ] E) 1).exists_isMinOn
    ⟨idE,hunit⟩ hF.continuousOn
  have hT1 : ‖T‖ = 1 := by simpa [Metric.mem_sphere] using hT
  have ht : 0 < F T := hpos T (norm_ne_zero_iff.mp (by rw [hT1]; norm_num))
  have hI : 0 < F idE := lt_of_lt_of_le ht (hmin hunit)
  let R := (F idE / F T) ^ (1/p)
  have hR : 0 < R := by unfold R; positivity
  have hbound (S : E →L[ℝ] E) (hs : F S ≤ F idE) : ‖S‖ ≤ R := by
    by_cases hz : S = 0
    · simpa [hz] using hR.le
    have hn := norm_pos_iff.mpr hz
    have hu : ‖S‖⁻¹ • S ∈ Metric.sphere (0 : E →L[ℝ] E) 1 := by
      rw [Metric.mem_sphere,dist_zero_right]
      exact (norm_smul (‖S‖⁻¹) S).trans (by rw [Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne'])
    have h : F T ≤ F (‖S‖⁻¹ • S) := hmin hu
    have he : F (‖S‖⁻¹ • S) = (‖S‖^p)⁻¹ * F S := by
      unfold F lewisEnergy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),
        Real.mul_rpow (by positivity) (norm_nonneg _),Real.inv_rpow hn.le]
    rw [he,inv_mul_eq_div] at h
    have h1 := (le_div_iff₀ (by positivity : 0 < ‖S‖^p)).mp h
    have h2 : ‖S‖^p ≤ F idE / F T := (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact h1.trans hs)
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ 1/p)
    rw [← Real.rpow_mul hn.le,mul_one_div,div_self hp.ne',Real.rpow_one] at h3
    exact h3
  let K := Metric.closedBall (0 : E →L[ℝ] E) R ∩ {S : E →L[ℝ] E | S.det = 1}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_eq ContinuousLinearMap.continuous_det continuous_const)
  have hk : idE ∈ K := ⟨by rw [Metric.mem_closedBall,dist_zero_right]; exact hbound _ le_rfl,hId⟩
  obtain ⟨A,hA,hminA⟩ := hK.exists_isMinOn ⟨idE,hk⟩ hF.continuousOn
  have hAn : A ≠ 0 := by
    intro he
    have hdet := hA.2
    change LinearMap.det A.toLinearMap = 1 at hdet
    have hd : Module.finrank ℝ E ≠ 0 :=
      Nat.ne_of_gt (Module.finrank_pos_iff.mpr (inferInstance : Nontrivial E))
    simp [he, hd] at hdet
  refine ⟨A,hA.2,hpos _ hAn,?_⟩
  intro S hs
  rcases le_total (F S) (F idE) with h|h
  · exact hminA ⟨by rw [Metric.mem_closedBall,dist_zero_right]; exact hbound S h,hs⟩
  · exact (hminA hk).trans h

#print axioms lewis_minimum
end PTLewis

