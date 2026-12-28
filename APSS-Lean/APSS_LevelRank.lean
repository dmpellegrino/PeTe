module
public import APSS_MatrixSupportCounting
public import Mathlib.Order.Interval.Finset.Fin
public section
open scoped BigOperators
namespace APSS

/-- From counts at each level to the bound on every rank in the ordered family. -/
theorem level_rank_bound {M : ℕ} (level : Fin M → ℕ) (hmono : Monotone level)
    (hpos : ∀ i, 0 < level i) {L A : ℝ} (hA : 0 ≤ A)
    (hcount : ∀ h : ℕ, 0 < h →
      ((Finset.univ.filter fun i : Fin M => level i = h).card : ℝ) ≤
        Real.exp (L+A*(h:ℝ))) (j : Fin M) :
    (j.val:ℝ)+1 ≤ (level j:ℝ)*Real.exp (L+A*(level j:ℝ)) := by
  let F := Finset.Iic j
  let H := Finset.Icc 1 (level j)
  have hmap : (↑F : Set (Fin M)).MapsTo level H := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨hpos i,hmono (Finset.mem_Iic.mp hi)⟩
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  have he : (F.card : ℝ) = ∑ h ∈ H, ((F.filter fun i => level i = h).card : ℝ) := by
    exact_mod_cast hcard
  have hH : H.card = level j := by
    simp [H,Nat.card_Icc]
  calc
    _ = (F.card : ℝ) := by dsimp [F]; rw [Fin.card_Iic]; push_cast; rfl
    _ = _ := he
    _ ≤ ∑ h ∈ H, Real.exp (L+A*(level j:ℝ)) := by
      apply Finset.sum_le_sum
      intro h hh
      have hhh := Finset.mem_Icc.mp hh
      have hs : F.filter (fun i => level i = h) ⊆ Finset.univ.filter (fun i => level i = h) := by
        intro i hi
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
        exact hi.2
      calc
        _ ≤ ((Finset.univ.filter fun i : Fin M => level i = h).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hs
        _ ≤ Real.exp (L+A*(h:ℝ)) := hcount h hhh.1
        _ ≤ _ := Real.exp_le_exp.mpr (by gcongr; exact_mod_cast hhh.2)
    _ = _ := by simp [hH]

#print axioms level_rank_bound
end APSS
