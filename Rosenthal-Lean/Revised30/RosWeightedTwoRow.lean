import RosWeightedFiniteCoupling
open Finset
namespace RosWeighted
noncomputable section
variable {X E : Type} [Fintype X] [DecidableEq X] [Nonempty X] [SeminormedAddCommGroup E]

def rowAverage (f : E → ℝ) (v : X → E) : ℝ :=
  (∑ s, f (v s))/(Fintype.card X:ℝ)

/-- Replacing at most two rows, each by a vector at distance at most
2a, changes the empirical mean by at most 4aL/M. -/
theorem two_row_average_bound (f : E → ℝ) (L a : ℝ) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hf : ∀ x y, |f x-f y| ≤ L*‖x-y‖)
    (v w : X → E) (s t : X) (hfix : ∀ u, u ≠ s → u ≠ t → v u = w u)
    (hs : ‖v s-w s‖ ≤ 2*a) (ht : ‖v t-w t‖ ≤ 2*a) :
    |rowAverage f v-rowAverage f w| ≤ 4*a*L/(Fintype.card X:ℝ) := by
  classical
  have hX : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hpoint (u : X) : |f (v u)-f (w u)| ≤
      (if u ∈ ({s,t}:Finset X) then 2*a*L else 0) := by
    by_cases h : u ∈ ({s,t}:Finset X)
    · rw [if_pos h]
      rcases mem_insert.mp h with h | h
      · subst u
        exact (hf _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hs hL])
      · have he := mem_singleton.mp h
        subst u
        exact (hf _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left ht hL])
    · have h1 : u ≠ s := fun he => h (he ▸ mem_insert_self s {t})
      have h2 : u ≠ t := fun he => by subst u; exact h (mem_insert_of_mem (mem_singleton_self t))
      rw [if_neg h,hfix u h1 h2,sub_self,abs_zero]
  unfold rowAverage
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hX]
  apply div_le_div_of_nonneg_right _ hX.le
  calc
    _ ≤ ∑ u : X, |f (v u)-f (w u)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : X, (if u ∈ ({s,t}:Finset X) then 2*a*L else 0) := sum_le_sum fun u _ => hpoint u
    _ = (({s,t}:Finset X).card:ℝ)*(2*a*L) := by
      have he : (univ.filter fun u : X => u ∈ ({s,t}:Finset X)) = {s,t} := by ext u; simp
      rw [← sum_filter,he,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have hc : (({s,t}:Finset X).card:ℝ) ≤ 2 := by
        exact_mod_cast (card_insert_le s ({t}:Finset X)).trans (by simp)
      nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*a*L by positivity)]

/-- Replacing one contribution, or swapping two contributions whose
moduli are both bounded by a, meets the two-row hypothesis. -/
theorem two_row_replacement_bound (f : E → ℝ) (L a : ℝ) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hf : ∀ x y, |f x-f y| ≤ L*‖x-y‖)
    (base old new : X → E) (s t : X)
    (hfix : ∀ u, u ≠ s → u ≠ t → old u = new u)
    (h1 : ‖old s‖ ≤ a) (h2 : ‖new s‖ ≤ a)
    (h3 : ‖old t‖ ≤ a) (h4 : ‖new t‖ ≤ a) :
    |rowAverage f (fun u => base u+old u)-rowAverage f (fun u => base u+new u)| ≤
      4*a*L/(Fintype.card X:ℝ) := by
  apply two_row_average_bound f L a hL ha hf _ _ s t
  · intro u hu hu'
    rw [hfix u hu hu']
  · rw [add_sub_add_left_eq_sub]
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [add_sub_add_left_eq_sub]
    exact (norm_sub_le _ _).trans (by linarith)

#print axioms two_row_average_bound
#print axioms two_row_replacement_bound
end
end RosWeighted
