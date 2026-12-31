import RosWeightedLargeDistBlock
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] 

theorem large_dist_sum_power_le {I : Type} (s : Finset I) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (q : ℝ) (hq : 1 ≤ q) :
    ∑ i ∈ s, (a i)^q ≤ (∑ i ∈ s, a i)^q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (show q ≠ 0 by linarith)]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (add_le_add_left ih _).trans (Real.add_rpow_le_rpow_add (ha i) (sum_nonneg fun j _ => ha j) hq)

theorem large_dist_frame_lower (p : ℝ) (hp : 2 < p) {m L : ℕ} (hL : 0 < L)
    (J : (Fin m → K) →ₗ[K] (Fin L → K))
    (hJ2 : ∀ u, (∑ a, ‖J u a‖^(2:ℝ))/(L:ℝ) = ∑ i, ‖u i‖^2)
    (u : Fin m → K) :
    (∑ i, ‖u i‖^2)^(p/2) ≤ (∑ a, ‖J u a‖^p)/(L:ℝ) := by
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  rw [← hJ2 u,Real.div_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hLr.le]
  have hh := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (univ : Finset (Fin L))
    (f := fun a => ‖J u a‖^(2:ℝ)) (show 1 ≤ p/2 by linarith)
    (fun a _ => Real.rpow_nonneg (norm_nonneg _) _)
  simp only [card_univ,Fintype.card_fin] at hh
  simp_rw [← Real.rpow_mul (norm_nonneg _),show (2:ℝ)*(p/2)=p by ring] at hh
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hLr _)).2
  rw [Real.rpow_sub hLr,Real.rpow_one] at hh
  convert hh using 1
  field_simp [hLr.ne']
  <;> ring

theorem large_dist_frame_scaled (p : ℝ) (hp : 2 < p) {m L : ℕ} (hL : 0 < L)
    (J : (Fin m → K) →ₗ[K] (Fin L → K)) :
    ∃ S : (Fin m → K) →ₗ[K] (Fin L → K), ∀ u,
      (∑ a, ‖S u a‖^p) = (∑ a, ‖J u a‖^p)/(L:ℝ) := by
  let c := (L:ℝ)^(-1/p)
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  have hc : 0 ≤ c := Real.rpow_nonneg hLr.le _
  refine ⟨(c:K) • J,?_⟩
  intro u
  simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,norm_mul,RCLike.norm_ofReal,abs_of_nonneg hc]
  simp_rw [Real.mul_rpow hc (norm_nonneg _)]
  rw [← mul_sum]
  have hcp : c^p = (L:ℝ)⁻¹ := by
    unfold c
    rw [← Real.rpow_mul hLr.le, show -1/p*p = -1 by field_simp,Real.rpow_neg_one]
  rw [hcp,div_eq_inv_mul]

theorem large_dist_head_blocks (p : ℝ) (hp : 2 < p) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hframe : EuclideanFrame p K A C) {k : ℕ} (t : ℝ) (ht : 1 ≤ t) :
    ∃ N : ℕ, (N:ℝ) ≤ A*(2:ℝ)^p*((k:ℝ)+(k:ℝ)^(p/2)/t^p) ∧
      ∃ S : (Fin k → K) →ₗ[K] (Fin N → K), ∀ z,
        (∑ i, ‖z i‖^2)^(p/2)/t^p ≤ ∑ a, ‖S z a‖^p ∧
        ∑ a, ‖S z a‖^p ≤ C*(∑ i, ‖z i‖^2)^(p/2) := by
  by_cases hk : k = 0
  · subst k
    refine ⟨0,by simp [Real.zero_rpow (show p/2 ≠ 0 by linarith)],0,?_⟩
    intro z
    simp [Real.zero_rpow (show p/2 ≠ 0 by linarith)]
  have hk' : 0 < k := Nat.pos_of_ne_zero hk
  obtain ⟨s,m,hs,hm,hksm,hsp,hdim⟩ := large_dist_partition p hp k hk' t ht
  obtain ⟨L,hL,hLc,J,hJ2,hJp⟩ := hframe m hm
  have hL0 : 0 < L := by obtain ⟨e,rfl⟩ := hL; positivity
  obtain ⟨J',hJ'⟩ := large_dist_frame_scaled p hp hL0 J
  refine ⟨s*L,?_,largeDistBlockOutput (s:=s) J',?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hLc (Nat.cast_nonneg s)).trans
      (by rw [show (s:ℝ)*(A*(m:ℝ)^(p/2))=A*((s:ℝ)*(m:ℝ)^(p/2)) by ring]
          exact (mul_le_mul_of_nonneg_left hdim hA).trans_eq (by ring))
  intro z
  let V := fun j : Fin s => ∑ i, ‖largeDistBlockInput (m:=m) j z i‖^2
  have hV0 : ∀ j, 0 ≤ V j := fun j => sum_nonneg fun _ _ => sq_nonneg _
  have hV : (∑ j, V j) = ∑ i, ‖z i‖^2 := largeDistBlockInput_second hksm z
  rw [← hV,largeDistBlockOutput_power]
  simp_rw [hJ']
  constructor
  · have hh := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (univ : Finset (Fin s))
      (f:=V) (show 1≤p/2 by linarith) (fun j _ => hV0 j)
    simp only [card_univ,Fintype.card_fin] at hh
    have hU : (∑ j, V j)^(p/2) ≤ t^p*(∑ j, (V j)^(p/2)) :=
      hh.trans (mul_le_mul_of_nonneg_right hsp (sum_nonneg fun j _ => Real.rpow_nonneg (hV0 j) _))
    have ht0 : 0 < t^p := Real.rpow_pos_of_pos (by linarith) _
    exact ((div_le_iff₀ ht0).2 (by simpa [mul_comm] using hU)).trans
      (sum_le_sum fun j _ => large_dist_frame_lower p hp hL0 J hJ2 _)
  · exact (sum_le_sum fun j _ => hJp (largeDistBlockInput j z)).trans
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (large_dist_sum_power_le _ V hV0 _ (by linarith)) hC)

#print axioms large_dist_head_blocks
end
end RosWeighted
