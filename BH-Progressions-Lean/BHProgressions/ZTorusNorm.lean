import BHProgressions.Witness

/-! Supremum of a finite character polynomial, and elementary norm facts.
The construction uses a genuine supremum of evaluations, not an abstract
norm parameter. It works for the full unit torus or a finite grid. -/

open scoped BigOperators
namespace BHProgressions.TorusNorm
variable {G Ω : Type*}

noncomputable def evaluate (S : Finset G) (c : G → ℂ) (chi : G → Ω → ℂ) (z : Ω) : ℂ :=
  ∑ a ∈ S, c a * chi a z
noncomputable def supNorm (S : Finset G) (c : G → ℂ) (chi : G → Ω → ℂ) : ℝ :=
  sSup (Set.range fun z => ‖evaluate S c chi z‖)

theorem eval_norm_le_l1 (S : Finset G) (c : G → ℂ) (chi : G → Ω → ℂ)
    (hu : ∀ a z, ‖chi a z‖ = 1) (z : Ω) :
    ‖evaluate S c chi z‖ ≤ ∑ a ∈ S, ‖c a‖ := by
  unfold evaluate
  calc
    _ ≤ ∑ a ∈ S, ‖c a * chi a z‖ := norm_sum_le S _
    _ = ∑ a ∈ S, ‖c a‖ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [norm_mul, hu, mul_one]

theorem boundedRange (S : Finset G) (c : G → ℂ) (chi : G → Ω → ℂ)
    (hu : ∀ a z, ‖chi a z‖ = 1) :
    BddAbove (Set.range fun z => ‖evaluate S c chi z‖) := by
  refine ⟨∑ a ∈ S, ‖c a‖, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact eval_norm_le_l1 S c chi hu z

theorem eval_norm_le_sup (S : Finset G) (c : G → ℂ) (chi : G → Ω → ℂ)
    (hu : ∀ a z, ‖chi a z‖ = 1) (z : Ω) :
    ‖evaluate S c chi z‖ ≤ supNorm S c chi := by
  unfold supNorm
  exact le_csSup (boundedRange S c chi hu) ⟨z, rfl⟩

theorem supNorm_nonneg [Nonempty Ω] (S : Finset G) (c : G → ℂ) (chi : G → Ω → ℂ)
    (hu : ∀ a z, ‖chi a z‖ = 1) : 0 ≤ supNorm S c chi := by
  obtain ⟨z⟩ := (show Nonempty Ω from inferInstance)
  exact (norm_nonneg (evaluate S c chi z)).trans (eval_norm_le_sup S c chi hu z)

theorem supNorm_le_l1 [Nonempty Ω] (S : Finset G) (c : G → ℂ) (chi : G → Ω → ℂ)
    (hu : ∀ a z, ‖chi a z‖ = 1) : supNorm S c chi ≤ ∑ a ∈ S, ‖c a‖ := by
  unfold supNorm
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨z, rfl⟩
  exact eval_norm_le_l1 S c chi hu z

theorem eval_erase [DecidableEq G] (S : Finset G) (c : G → ℂ) (chi : G → Ω → ℂ)
    {a : G} (ha : a ∈ S) (z : Ω) :
    evaluate (S.erase a) c chi z = evaluate S c chi z - c a * chi a z := by
  unfold evaluate
  apply (eq_sub_iff_add_eq).2
  exact Finset.sum_erase_add S (fun j => c j * chi j z) ha

theorem supNorm_erase_le [DecidableEq G] [Nonempty Ω]
    (S : Finset G) (c : G → ℂ) (chi : G → Ω → ℂ)
    (hu : ∀ a z, ‖chi a z‖ = 1) {a : G} (ha : a ∈ S) :
    supNorm (S.erase a) c chi ≤ supNorm S c chi + ‖c a‖ := by
  unfold supNorm
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨z, rfl⟩
  change ‖evaluate (S.erase a) c chi z‖ ≤ _ + ‖c a‖
  rw [eval_erase S c chi ha z]
  calc
    _ ≤ ‖evaluate S c chi z‖ + ‖c a * chi a z‖ := norm_sub_le _ _
    _ = ‖evaluate S c chi z‖ + ‖c a‖ := by rw [norm_mul, hu, mul_one]
    _ ≤ sSup (Set.range fun z => ‖evaluate S c chi z‖) + ‖c a‖ :=
      add_le_add (eval_norm_le_sup S c chi hu z) le_rfl

theorem eval_scale (S : Finset G) (c : G → ℂ) (chi : G → Ω → ℂ) (t : ℂ) (z : Ω) :
    evaluate S (fun a => t*c a) chi z = t * evaluate S c chi z := by
  unfold evaluate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem supNorm_scale [Nonempty Ω] (S : Finset G) (c : G → ℂ) (chi : G → Ω → ℂ)
    (hu : ∀ a z, ‖chi a z‖ = 1) (t : ℂ) :
    supNorm S (fun a => t*c a) chi = ‖t‖ * supNorm S c chi := by
  have hupper : supNorm S (fun a => t*c a) chi ≤ ‖t‖ * supNorm S c chi := by
    unfold supNorm
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨z, rfl⟩
    change ‖evaluate S (fun a => t*c a) chi z‖ ≤ _
    rw [eval_scale, norm_mul]
    exact mul_le_mul_of_nonneg_left (eval_norm_le_sup S c chi hu z) (norm_nonneg t)
  refine le_antisymm hupper ?_
  by_cases ht : t = 0
  · simpa [ht] using supNorm_nonneg S (fun a => t*c a) chi hu
  · have hp : 0 < ‖t‖ := norm_pos_iff.mpr ht
    have hlower : supNorm S c chi ≤ supNorm S (fun a => t*c a) chi / ‖t‖ := by
      unfold supNorm
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨z, rfl⟩
      apply (le_div_iff₀ hp).2
      have h := eval_norm_le_sup S (fun a => t*c a) chi hu z
      rw [eval_scale, norm_mul] at h
      simpa only [supNorm, mul_comm] using h
    simpa only [mul_comm] using (le_div_iff₀ hp).1 hlower

/-- Actual integer-frequency characters of the full torus. -/
noncomputable def torusChi {ι : Type*} [Fintype ι] (a : ι → ℤ) (z : ι → Circle) : ℂ :=
  (Witness.torusChar a z : ℂ)

theorem torusChi_unit {ι : Type*} [Fintype ι] (a : ι → ℤ) (z : ι → Circle) :
    ‖torusChi a z‖ = 1 := by
  exact Circle.norm_coe (Witness.torusChar a z)

end BHProgressions.TorusNorm
#print axioms BHProgressions.TorusNorm.eval_norm_le_l1
#print axioms BHProgressions.TorusNorm.boundedRange
#print axioms BHProgressions.TorusNorm.eval_norm_le_sup
#print axioms BHProgressions.TorusNorm.supNorm_nonneg
#print axioms BHProgressions.TorusNorm.supNorm_le_l1
#print axioms BHProgressions.TorusNorm.eval_erase
#print axioms BHProgressions.TorusNorm.supNorm_erase_le
#print axioms BHProgressions.TorusNorm.eval_scale
#print axioms BHProgressions.TorusNorm.supNorm_scale
#print axioms BHProgressions.TorusNorm.torusChi_unit
