import NetTailC
import EntropyC
import GridC
namespace TypicalBH
open Real MeasureTheory Radial
theorem firstGridC (m d : ℕ) (hm : 3 ≤ m) (hd : 1 ≤ d) :
    let n := d+1
    let A := √(((n:ℝ)-1)*m*(m+n)/(n*(n+1):ℝ))
    ∃ G : Finset (BoxC d),
      (∀ θ : BoxC d, ∃ φ ∈ G, ∀ i, |(θ i).val - (φ i).val| ≤ 1/log m/A) ∧
      ∀ s : ℝ, 0 ≤ s →
      (gaussian (Coeff (full m (d+1)))).real {a | ∃ θ ∈ G, s < ‖boxField θ a‖} ≤
        exp (height m n + ((n:ℝ)-1)*log (10*log m) - s^2) := by
  intro n A
  have hn : 2 ≤ n := by unfold n; omega
  have hp : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hl : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨G,hG,hcov⟩ := gridC d (show 0 < 1/log m/A by positivity)
  refine ⟨G,hcov,fun s hs => (netTailC m G hs).trans ?_⟩
  rw [sub_eq_add_neg, exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  let M := (⌈2*π/(1/log m/A)⌉₊+1)^d
  have hM : 0 < (M:ℝ) := by unfold M; positivity
  refine (show (G.card:ℝ) ≤ M by exact_mod_cast hG).trans ?_
  rw [← log_le_log_iff hM (exp_pos _), log_exp]
  exact gridEntropy m n hm hn
#print axioms firstGridC
end TypicalBH

