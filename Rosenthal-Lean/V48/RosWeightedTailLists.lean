import RosWeightedGroupSlots
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K]

theorem dyadic_tail_lists (p : ℝ) (hp : 2 < p) {n : ℕ} (hn : 0 < n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    ∃ J : ℕ, ∃ l : Fin J → ℕ, (∀ j, ∃ e : ℕ, l j = 2^e) ∧
      (∑ j, (l j:ℝ)^(1/(p-1))) ≤
        (2:ℝ)^(alpha p*(2*p/(p-1)))*(∑ i, w i^(2*p/(p-1)))+
          (n:ℝ)^(1/(p-1))*((2:ℝ)^(1/(p-1))/((2:ℝ)^(1/(p-1))-1)+2) ∧
      ∃ G : (Fin n → K) →ₗ[K] ((j : Fin J) → Fin (l j) → K),
        (∀ x, listMoment 2 (G x) = ∑ i, (w i*‖x i‖)^2) ∧
        ∀ x, listMoment p (G x) ≤ ∑ i, ‖x i‖^p := by
  classical
  obtain ⟨exp,hex,hbudget⟩ := global_grouping_budget hp hn w hw hw1
  let d := Nat.log 2 n+1
  let level : Fin n → Fin d := fun i => ⟨exp i,Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) (hex i).1)⟩
  let size : Fin d → ℕ := fun e => 2^e.val
  obtain ⟨J,l,ι,hι,hl,hcost⟩ := grouped_slots level size (fun _ => by dsimp [size]; positivity)
  have hdy (j : Fin J) : ∃ e : ℕ, l j=2^e := by
    obtain ⟨e,he⟩ := hl j
    exact ⟨e.val,he⟩
  have hlen (j : Fin J) : 0 < l j := by obtain ⟨e,he⟩ := hdy j; rw [he]; positivity
  have hfit (i : Fin n) : (l (ι i).1:ℝ)^alpha p*w i ≤ 1 := by
    rw [hι i]
    simpa [size,level] using (hex i).2
  refine ⟨J,l,hdy,?_,slotMap ι w,slotMap_second ι hlen w hw,slotMap_p p hp ι hlen w hw hfit⟩
  rw [hcost]
  have hsum : (∑ e : Fin d, (⌈((univ.filter (fun i : Fin n => level i = e)).card:ℝ)/(size e:ℝ)⌉₊:ℝ)*(size e:ℝ)^(1/(p-1))) =
      ∑ e ∈ range d, (⌈((univ.filter (fun i : Fin n => exp i = e)).card:ℝ)/(2:ℝ)^e⌉₊:ℝ)*((2:ℝ)^e)^(1/(p-1)) := by
    rw [sum_range]
    apply sum_congr rfl
    intro e he
    have hfilter : (univ.filter (fun i : Fin n => level i = e)) = univ.filter (fun i : Fin n => exp i = e.val) := by
      ext i
      simp [level,Fin.ext_iff]
    rw [hfilter]
    simp [size]
  rw [hsum]
  exact hbudget

#print axioms dyadic_tail_lists
end
end RosWeighted
