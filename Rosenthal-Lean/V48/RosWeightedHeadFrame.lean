import RosWeightedUpperBudget
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K]

def weightedHead {n : ℕ} (w : Fin n → ℝ) (k : Fin (n+1)) :
    (Fin n → K) →ₗ[K] (Fin k.val → K) where
  toFun x i := (w ⟨i.val,by omega⟩:K)*x ⟨i.val,by omega⟩
  map_add' x y := by funext i; simp [mul_add]
  map_smul' c x := by funext i; simp [mul_left_comm]

theorem weightedHead_second {n : ℕ} (w : Fin n → ℝ) (k : Fin (n+1))
    (hw : ∀ i, 0 ≤ w i) (x : Fin n → K) :
    ∑ i, ‖weightedHead w k x i‖^2 = ∑ i : Fin n, if i.val < k.val then (w i*‖x i‖)^2 else 0 := by
  classical
  let e : Fin k.val ↪ Fin n := Fin.castLEEmb (by omega)
  have he : (univ.map e : Finset (Fin n)) = univ.filter fun i => i.val < k.val := by
    ext i
    simp only [mem_map,mem_univ,true_and,mem_filter]
    constructor
    · rintro ⟨a,rfl⟩
      exact a.isLt
    · intro h
      exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩
  rw [← sum_filter,← he,sum_map]
  apply sum_congr rfl
  intro i hi
  simp [weightedHead,norm_mul,RCLike.norm_ofReal,abs_of_nonneg (hw _),e]
  rfl

def headFrameMap {n L : ℕ} (w : Fin n → ℝ) (k : Fin (n+1))
    (A : (Fin k.val → K) →ₗ[K] (Fin L → K)) :
    (Fin n → K) →ₗ[K] ((j : Fin 1) → Fin ((fun _ : Fin 1 => L) j) → K) where
  toFun x _ := A (weightedHead w k x)
  map_add' x y := by funext j; simp
  map_smul' c x := by funext j; simp

theorem headFrameMap_moment {n L : ℕ} (w : Fin n → ℝ) (k : Fin (n+1))
    (A : (Fin k.val → K) →ₗ[K] (Fin L → K)) (r : ℝ) (x : Fin n → K) :
    listMoment r (headFrameMap w k A x) = (∑ a, ‖A (weightedHead w k x) a‖^r)/(L:ℝ) := by
  simp [listMoment,headFrameMap]

theorem headFrameMap_second {n L : ℕ} (w : Fin n → ℝ) (k : Fin (n+1))
    (hw : ∀ i, 0 ≤ w i) (A : (Fin k.val → K) →ₗ[K] (Fin L → K))
    (hA : ∀ u, (∑ a, ‖A u a‖^(2:ℝ))/(L:ℝ) = ∑ i, ‖u i‖^2)
    (x : Fin n → K) :
    listMoment 2 (headFrameMap w k A x) = ∑ i : Fin n, if i.val < k.val then (w i*‖x i‖)^2 else 0 := by
  rw [headFrameMap_moment,hA,weightedHead_second w k hw]

#print axioms weightedHead_second
#print axioms headFrameMap_second
end
end RosWeighted
