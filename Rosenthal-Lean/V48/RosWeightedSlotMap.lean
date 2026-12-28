import RosWeightedEmbeddingRepeat
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] {n J : ℕ} {l : Fin J → ℕ}

def slotEntry (ι : Fin n ↪ (Σ j : Fin J, Fin (l j))) (w : Fin n → ℝ)
    (x : Fin n → K) (u : Σ j : Fin J, Fin (l j)) : K :=
  if h : ∃ i, ι i = u then (Real.sqrt (l u.1 : ℝ):K)*(w (Classical.choose h):K)*x (Classical.choose h) else 0

theorem slotEntry_at (ι : Fin n ↪ (Σ j : Fin J, Fin (l j))) (w : Fin n → ℝ)
    (x : Fin n → K) (i : Fin n) :
    slotEntry ι w x (ι i) = (Real.sqrt (l (ι i).1 : ℝ):K)*(w i:K)*x i := by
  unfold slotEntry
  have h : ∃ j, ι j = ι i := ⟨i,rfl⟩
  rw [dif_pos h,show Classical.choose h=i from ι.injective (Classical.choose_spec h)]

def slotMap (ι : Fin n ↪ (Σ j : Fin J, Fin (l j))) (w : Fin n → ℝ) :
    (Fin n → K) →ₗ[K] ((j : Fin J) → Fin (l j) → K) where
  toFun x j a := slotEntry ι w x ⟨j,a⟩
  map_add' x y := by
    funext j a
    unfold slotEntry
    by_cases h : ∃ i, ι i = ⟨j,a⟩ <;> simp [h,mul_add]
  map_smul' c x := by
    funext j a
    unfold slotEntry
    by_cases h : ∃ i, ι i = ⟨j,a⟩ <;> simp [h,mul_left_comm]

theorem slotMap_moment (r : ℝ) (hr : r ≠ 0) (ι : Fin n ↪ (Σ j : Fin J, Fin (l j)))
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin n → K) :
    listMoment r (slotMap ι w x) =
      ∑ i, (Real.sqrt (l (ι i).1:ℝ)*w i*‖x i‖)^r/(l (ι i).1:ℝ) := by
  classical
  unfold listMoment
  simp only [sum_div]
  let f : (Σ j : Fin J, Fin (l j)) → ℝ :=
    fun u => ‖slotEntry ι w x u‖^r/(l u.1:ℝ)
  change (∑ j, ∑ a, f ⟨j,a⟩) = _
  rw [← Fintype.sum_sigma]
  have he : (∑ u, f u) = ∑ u ∈ (univ.map ι), f u := by
    apply (sum_subset (subset_univ _) ?_).symm
    intro u hu hnu
    have h : ¬∃ i, ι i = u := by
      rintro ⟨i,hi⟩
      exact hnu (mem_map.mpr ⟨i,mem_univ _,hi⟩)
    simp [f,slotEntry,h,Real.zero_rpow hr]
  rw [he,sum_map]
  apply sum_congr rfl
  intro i hi
  simp [f,slotEntry_at,norm_mul,RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (hw i)]

theorem slotMap_second (ι : Fin n ↪ (Σ j : Fin J, Fin (l j))) (hl : ∀ j, 0 < l j)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin n → K) :
    listMoment 2 (slotMap ι w x) = ∑ i, (w i*‖x i‖)^2 := by
  rw [slotMap_moment 2 (by norm_num) ι w hw]
  apply sum_congr rfl
  intro i hi
  rw [Real.rpow_two,list_entry_second (Nat.cast_pos.mpr (hl _)),mul_pow]

theorem slotMap_p (p : ℝ) (hp : 2 < p) (ι : Fin n ↪ (Σ j : Fin J, Fin (l j)))
    (hl : ∀ j, 0 < l j) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hfit : ∀ i, (l (ι i).1:ℝ)^alpha p*w i ≤ 1) (x : Fin n → K) :
    listMoment p (slotMap ι w x) ≤ ∑ i, ‖x i‖^p := by
  rw [slotMap_moment p (by linarith) ι w hw]
  exact sum_le_sum fun i _ => list_entry_p hp (Nat.cast_pos.mpr (hl _)) (hw i) (norm_nonneg _) (hfit i)

#print axioms slotMap_moment
#print axioms slotMap_second
#print axioms slotMap_p
end
end RosWeighted
