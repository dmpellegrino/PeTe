import RosWeightedListConcat
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] {n : ℕ}

def cutWeights (w : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  fun i => if k ≤ i.val then w i else 0

theorem head_tail_lists (p : ℝ) (hp : 2 < p) (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (k : ℕ)
    (J₀ : ℕ) (l₀ : Fin J₀ → ℕ) (hdy : ∀ j, ∃ e : ℕ, l₀ j=2^e)
    (G₀ : (Fin n → K) →ₗ[K] ((j : Fin J₀) → Fin (l₀ j) → K))
    (hV₀ : ∀ x, listMoment 2 (G₀ x) = ∑ i, if i.val < k then (w i*‖x i‖)^2 else 0)
    (C : ℝ) (hP₀ : ∀ x, listMoment p (G₀ x) ≤ C*(∑ i, (w i*‖x i‖)^2)^(p/2)) :
    ∃ J : ℕ, ∃ l : Fin J → ℕ, (∀ j, ∃ e : ℕ, l j=2^e) ∧
      (∑ j, (l j:ℝ)^(1/(p-1))) ≤
        (∑ j, (l₀ j:ℝ)^(1/(p-1)))+
        (2:ℝ)^(alpha p*(2*p/(p-1)))*(∑ i, if k ≤ i.val then w i^(2*p/(p-1)) else 0)+
        (n:ℝ)^(1/(p-1))*((2:ℝ)^(1/(p-1))/((2:ℝ)^(1/(p-1))-1)+2) ∧
      ∃ G : (Fin n → K) →ₗ[K] ((j : Fin J) → Fin (l j) → K),
        (∀ x, listMoment 2 (G x) = ∑ i, (w i*‖x i‖)^2) ∧
        ∀ x, listMoment p (G x) ≤ C*(∑ i, (w i*‖x i‖)^2)^(p/2)+∑ i, ‖x i‖^p := by
  classical
  let wt := cutWeights w k
  have hwt (i : Fin n) : 0 ≤ wt i := by by_cases h : k ≤ i.val <;> simp [wt,cutWeights,h,hw i]
  have hwt1 (i : Fin n) : wt i ≤ 1 := by by_cases h : k ≤ i.val <;> simp [wt,cutWeights,h,hw1 i]
  obtain ⟨J₁,l₁,hdy₁,hcost,G₁,hV₁,hP₁⟩ := dyadic_tail_lists p hp hn wt hwt hwt1 (K:=K)
  let G := concatLists l₀ l₁ G₀ G₁
  refine ⟨_,concatLength l₀ l₁,concatLists_dyadic l₀ l₁ hdy hdy₁,?_,G,?_,?_⟩
  · rw [concatLists_cost]
    have he (i : Fin n) : wt i^(2*p/(p-1)) = if k ≤ i.val then w i^(2*p/(p-1)) else 0 := by
      by_cases h : k ≤ i.val <;> simp [wt,cutWeights,h,Real.zero_rpow (show 2*p/(p-1) ≠ 0 by exact div_ne_zero (by linarith) (by linarith))]
    simp_rw [he] at hcost
    linarith
  · intro x
    rw [show G=concatLists l₀ l₁ G₀ G₁ by rfl,concatLists_moment,hV₀,hV₁,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases h : k ≤ i.val
    · simp [wt,cutWeights,h,not_lt.mpr h]
    · simp [wt,cutWeights,h,lt_of_not_ge h]
  · intro x
    rw [show G=concatLists l₀ l₁ G₀ G₁ by rfl,concatLists_moment]
    exact add_le_add (hP₀ x) (hP₁ x)

#print axioms head_tail_lists
end
end RosWeighted
