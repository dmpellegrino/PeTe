import RosWeightedTailLists
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] {n J₁ J₂ : ℕ}
variable (l₁ : Fin J₁ → ℕ) (l₂ : Fin J₂ → ℕ)
def sumLength : Fin J₁ ⊕ Fin J₂ → ℕ := Sum.elim l₁ l₂
def sumLists (g₁ : (j : Fin J₁) → Fin (l₁ j) → K)
    (g₂ : (j : Fin J₂) → Fin (l₂ j) → K) :
    (j : Fin J₁ ⊕ Fin J₂) → Fin (sumLength l₁ l₂ j) → K
  | .inl j => g₁ j
  | .inr j => g₂ j
def concatIndex : Fin (Fintype.card (Fin J₁ ⊕ Fin J₂)) ≃ Fin J₁ ⊕ Fin J₂ :=
  (Fintype.equivFin _).symm
def concatLength : Fin (Fintype.card (Fin J₁ ⊕ Fin J₂)) → ℕ :=
  fun j => sumLength l₁ l₂ (concatIndex j)
def concatLists (G₁ : (Fin n → K) →ₗ[K] ((j : Fin J₁) → Fin (l₁ j) → K))
    (G₂ : (Fin n → K) →ₗ[K] ((j : Fin J₂) → Fin (l₂ j) → K)) :
    (Fin n → K) →ₗ[K] ((j : Fin (Fintype.card (Fin J₁ ⊕ Fin J₂))) → Fin (concatLength l₁ l₂ j) → K) where
  toFun x j := sumLists l₁ l₂ (G₁ x) (G₂ x) (concatIndex j)
  map_add' x y := by
    funext j
    change sumLists l₁ l₂ (G₁ (x+y)) (G₂ (x+y)) (concatIndex j) =
      sumLists l₁ l₂ (G₁ x) (G₂ x) (concatIndex j) + sumLists l₁ l₂ (G₁ y) (G₂ y) (concatIndex j)
    generalize concatIndex j = a
    cases a <;> simp [sumLists]
  map_smul' c x := by
    funext j
    change sumLists l₁ l₂ (G₁ (c • x)) (G₂ (c • x)) (concatIndex j) =
      c • sumLists l₁ l₂ (G₁ x) (G₂ x) (concatIndex j)
    generalize concatIndex j = a
    cases a <;> simp [sumLists]
theorem concatLists_moment (G₁ : (Fin n → K) →ₗ[K] ((j : Fin J₁) → Fin (l₁ j) → K))
    (G₂ : (Fin n → K) →ₗ[K] ((j : Fin J₂) → Fin (l₂ j) → K)) (r : ℝ) (x : Fin n → K) :
    listMoment r (concatLists l₁ l₂ G₁ G₂ x) = listMoment r (G₁ x)+listMoment r (G₂ x) := by
  unfold listMoment
  change (∑ j, (∑ a, ‖sumLists l₁ l₂ (G₁ x) (G₂ x) (concatIndex j) a‖^r)/(sumLength l₁ l₂ (concatIndex j):ℝ)) = _
  rw [(concatIndex (J₁:=J₁) (J₂:=J₂)).sum_comp
    (fun j => (∑ a, ‖sumLists l₁ l₂ (G₁ x) (G₂ x) j a‖^r)/(sumLength l₁ l₂ j:ℝ)),Fintype.sum_sum_type]
  rfl
theorem concatLists_cost (r : ℝ) :
    (∑ j, (concatLength l₁ l₂ j:ℝ)^r) = (∑ j, (l₁ j:ℝ)^r)+(∑ j, (l₂ j:ℝ)^r) := by
  change (∑ j, (sumLength l₁ l₂ (concatIndex j):ℝ)^r) = _
  rw [(concatIndex (J₁:=J₁) (J₂:=J₂)).sum_comp (fun j => (sumLength l₁ l₂ j:ℝ)^r),Fintype.sum_sum_type]
  rfl
theorem concatLists_dyadic (h₁ : ∀ j, ∃ e : ℕ, l₁ j=2^e) (h₂ : ∀ j, ∃ e : ℕ, l₂ j=2^e) :
    ∀ j, ∃ e : ℕ, concatLength l₁ l₂ j=2^e := by
  intro j
  change ∃ e : ℕ, sumLength l₁ l₂ (concatIndex j)=2^e
  cases (concatIndex j) with
  | inl i => exact h₁ i
  | inr i => exact h₂ i
#print axioms concatLists_moment
#print axioms concatLists_cost
#print axioms concatLists_dyadic
end
end RosWeighted
