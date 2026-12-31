import RosWeightedCopyOrder
open Finset
namespace RosWeighted
noncomputable section
variable {I X Q E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype Q] [DecidableEq Q] [Nonempty Q] [SeminormedAddCommGroup E]

theorem copy_concentration (v : I → X → Q → E) (w : I × X → ℝ)
    (hw : ∀ u, 0 ≤ w u) (hv : ∀ i a q, ‖v i a q‖ ≤ w (i,a))
    (hbudget : ∑ u, (w u)^2 ≤ (Fintype.card X:ℝ))
    (f : E → ℝ) (L r : ℝ) (hL : 0 < L) (hr : 0 < r)
    (F : CopySample I X Q → ℝ := fun ω => rowAverage f (copyRow v ω))
    (hF : F = fun ω => rowAverage f (copyRow v ω) := by rfl)
    (hf : ∀ x y, |f x-f y| ≤ L*‖x-y‖) :
    RosUnion.mass (univ.filter fun ω => r ≤ |F ω-(∑ z : CopySample I X Q, F z)/
      (Fintype.card (CopySample I X Q):ℝ)|) ≤
      2*Real.exp (-(Fintype.card X:ℝ)*r^2/(32*L^2)) := by
  classical
  subst F
  let N := Fintype.card (I × X)
  obtain ⟨e,he⟩ := decreasing_enumeration w
  let rank : I × X → ℕ := fun u => (e.symm u).val
  let a : ℕ → ℝ := fun n => if h : n < N then w (e ⟨n,h⟩) else 0
  have hinj : Function.Injective rank := fun u v h => e.symm.injective (Fin.ext h)
  have hN : ∀ u, rank u < N := fun u => (e.symm u).isLt
  have ha : ∀ n, 0 ≤ a n := by
    intro n
    unfold a
    split
    · exact hw _
    · exact le_rfl
  have hval (u : I × X) : a (rank u) = w u := by
    simp [a,hN u,rank]
  have hsorted (u v : I × X) (h : rank u ≤ rank v) : w v ≤ w u := by
    simpa using he (e.symm u) (e.symm v) h
  have hsum : ∑ n ∈ range N, (a n)^2 ≤ (Fintype.card X:ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ k : Fin N, (w (e k))^2 := by
        apply sum_congr rfl
        intro k hk
        simp [a,k.isLt]
      _ = ∑ u : I × X, (w u)^2 := e.sum_comp (fun u : I × X => (w u)^2)
      _ ≤ _ := hbudget
  apply sampling_concentration_scale N (copyLabel rank) _ a _ L r
    (by exact_mod_cast Fintype.card_pos) hL hr ha
    (copyLabel_zero rank) (fun x y h => congrArg _ (copyLabel_injective rank N hN h))
    (copyLabel_refines rank) _ hsum
  intro n x y hxy
  by_cases hex : ∃ u, rank u = n
  · obtain ⟨⟨i,b⟩,hb⟩ := hex
    refine ⟨copySwapEquiv i b (x.1 i b) (y.1 i b) (x.2 (i,b)) (y.2 (i,b)),
      copySwap_maps_fiber rank hinj n i b hb x y hxy,?_⟩
    intro z hz
    apply copySwap_row_change rank n i b hb x y z hxy hz v (a n) (ha n) _ f L hL.le hf
    intro c q hc
    apply (hv i c q).trans
    rw [← hb,hval]
    apply hsorted
    rwa [hb]
  · have hn : ∀ u, rank u ≠ n := fun u h => hex ⟨u,h⟩
    have h := copyLabel_no_step rank n hn x y hxy
    refine ⟨Equiv.refl _,?_,?_⟩
    · simp [h]
    · intro z hz
      simp only [Equiv.refl_apply,sub_self,abs_zero]
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (ha n)) hL.le) (by positivity)

#print axioms copy_concentration
end
end RosWeighted
