import RosWeightedSampleEmbedding
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] {J n : ℕ} {l : Fin J → ℕ}

theorem repeated_list_map (p : ℝ) (L : ℕ) (hL : 0 < L)
    (G : (Fin n → K) →ₗ[K] ((j : Fin J) → Fin (l j) → K)) :
    ∃ J' : ℕ, ∃ l' : Fin J' → ℕ,
      Antitone l' ∧ (∀ j', ∃ j, l' j'=l j) ∧
      (∑ j', (l' j':ℝ)^(1/(p-1))) = (L:ℝ)*(∑ j, (l j:ℝ)^(1/(p-1))) ∧
      ∃ G' : (Fin n → K) →ₗ[K] ((j : Fin J') → Fin (l' j) → K),
        (∀ x, listMoment 2 (G' x) = listMoment 2 (G x)) ∧
        (∀ x, listMoment p (G' x) = (L:ℝ)^(1-p/2)*listMoment p (G x)) := by
  classical
  let J' := Fintype.card (Fin L × Fin J)
  obtain ⟨e,he⟩ := decreasing_enumeration (fun a : Fin L × Fin J => (l a.2:ℝ))
  let l' : Fin J' → ℕ := fun j' => l (e j').2
  have hlmono : Antitone l' := by
    intro i j hij
    exact_mod_cast he i j hij
  have hcost : (∑ j', (l' j':ℝ)^(1/(p-1))) = (L:ℝ)*(∑ j, (l j:ℝ)^(1/(p-1))) := by
    change (∑ j', (l (e j').2:ℝ)^(1/(p-1))) = _
    rw [e.sum_comp (fun a : Fin L × Fin J => (l a.2:ℝ)^(1/(p-1)))]
    exact repeat_budget (L := L) (fun j : Fin J => (l j:ℝ)^(1/(p-1)))
  let scale : ℝ := (L:ℝ)^(-(1/2:ℝ))
  let G' : (Fin n → K) →ₗ[K] ((j : Fin J') → Fin (l' j) → K) :=
    { toFun := fun x j a => (scale:K)*G x (e j).2 a
      map_add' := by intro x y; funext j a; simp [mul_add]
      map_smul' := by intro c x; funext j a; simp [mul_left_comm] }
  have hscale : 0 ≤ scale := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hm (r : ℝ) (x : Fin n → K) :
      listMoment r (G' x) = (L:ℝ)*(scale^r*listMoment r (G x)) := by
    unfold listMoment
    change (∑ j : Fin J', (∑ a, ‖(scale:K)*G x (e j).2 a‖^r)/(l (e j).2:ℝ)) = _
    rw [e.sum_comp (fun t : Fin L × Fin J => (∑ a, ‖(scale:K)*G x t.2 a‖^r)/(l t.2:ℝ)),
      repeat_budget (L := L) (fun j : Fin J => (∑ a, ‖(scale:K)*G x j a‖^r)/(l j:ℝ))]
    simp only [norm_mul,RCLike.norm_ofReal,abs_of_nonneg hscale,
      Real.mul_rpow hscale (norm_nonneg _)]
    simp_rw [← mul_sum,mul_div_assoc]
    rw [← mul_sum]
  refine ⟨J',l',hlmono,fun j' => ⟨(e j').2,rfl⟩,hcost,G',?_ ,?_⟩
  · intro x
    rw [hm,Real.rpow_two]
    exact repeat_second (Nat.cast_pos.mpr hL)
  · intro x
    rw [hm]
    exact repeat_p (Nat.cast_pos.mpr hL)

#print axioms repeated_list_map
end
end RosWeighted
