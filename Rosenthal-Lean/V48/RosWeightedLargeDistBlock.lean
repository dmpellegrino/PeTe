import RosWeightedLargeDistPartition
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K]

def largeDistPad {k d : ℕ} (z : Fin k → K) (i : Fin d) : K :=
  if hi : i.val < k then z ⟨i.val,hi⟩ else 0

theorem largeDistPad_second {k d : ℕ} (hkd : k ≤ d) (z : Fin k → K) :
    ∑ i : Fin d, ‖largeDistPad z i‖^2 = ∑ i, ‖z i‖^2 := by
  classical
  let e : Fin k ↪ Fin d := Fin.castLEEmb hkd
  have hm : (univ.map e : Finset (Fin d)) = univ.filter fun i => i.val < k := by
    ext i
    simp only [mem_map,mem_univ,true_and,mem_filter]
    constructor
    · rintro ⟨a,rfl⟩
      exact a.isLt
    · intro h
      exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩
  have hh := sum_subset (f := fun i : Fin d => ‖largeDistPad z i‖^2)
    (show univ.map e ⊆ univ by exact subset_univ _) (by
      intro i hi hni
      rw [hm] at hni
      simp [largeDistPad,show ¬ i.val < k by simpa using hni])
  rw [← hh,sum_map]
  apply sum_congr rfl
  intro i hi
  simp [largeDistPad,e,Fin.castLEEmb]

def largeDistBlockInput {k s m : ℕ} (j : Fin s) :
    (Fin k → K) →ₗ[K] (Fin m → K) where
  toFun z a := largeDistPad z (finProdFinEquiv (j,a))
  map_add' x y := by
    funext a
    by_cases h : (finProdFinEquiv (j,a)).val < k
    · simp only [largeDistPad,dif_pos h,Pi.add_apply]
    · simp only [largeDistPad,dif_neg h,Pi.add_apply,add_zero]
  map_smul' r x := by
    funext a
    by_cases h : (finProdFinEquiv (j,a)).val < k
    · simp only [largeDistPad,dif_pos h,Pi.smul_apply,RingHom.id_apply]
    · simp only [largeDistPad,dif_neg h,Pi.smul_apply,smul_zero]

theorem largeDistBlockInput_second {k s m : ℕ} (h : k ≤ s*m) (z : Fin k → K) :
    ∑ j : Fin s, ∑ a : Fin m, ‖largeDistBlockInput j z a‖^2 = ∑ i, ‖z i‖^2 := by
  rw [← Fintype.sum_prod_type (fun i : Fin s × Fin m => ‖largeDistBlockInput i.1 z i.2‖^2)]
  change (∑ i : Fin s × Fin m, ‖largeDistPad z (finProdFinEquiv i)‖^2) = _
  rw [finProdFinEquiv.sum_comp (fun i : Fin (s*m) => ‖largeDistPad z i‖^2)]
  exact largeDistPad_second h z

def largeDistBlockOutput {k s m L : ℕ} (J : (Fin m → K) →ₗ[K] (Fin L → K)) :
    (Fin k → K) →ₗ[K] (Fin (s*L) → K) where
  toFun z i := J (largeDistBlockInput (finProdFinEquiv.symm i).1 z) (finProdFinEquiv.symm i).2
  map_add' x y := by funext i; simp
  map_smul' r x := by funext i; simp

theorem largeDistBlockOutput_power {k s m L : ℕ} (J : (Fin m → K) →ₗ[K] (Fin L → K))
    (p : ℝ) (z : Fin k → K) :
    ∑ i : Fin (s*L), ‖largeDistBlockOutput J z i‖^p =
      ∑ j : Fin s, ∑ a : Fin L, ‖J (largeDistBlockInput j z) a‖^p := by
  rw [← Fintype.sum_prod_type (fun i : Fin s × Fin L => ‖J (largeDistBlockInput i.1 z) i.2‖^p)]
  change _ = ∑ i : Fin s × Fin L, ‖J (largeDistBlockInput i.1 z) i.2‖^p
  exact finProdFinEquiv.symm.sum_comp (fun i : Fin s × Fin L => ‖J (largeDistBlockInput i.1 z) i.2‖^p)

#print axioms largeDistPad_second
#print axioms largeDistBlockInput_second
#print axioms largeDistBlockOutput_power
end
end RosWeighted
