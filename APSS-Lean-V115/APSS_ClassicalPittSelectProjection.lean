import APSS_ClassicalPittSelect
import APSS_PittCompactProjections
open Set Filter
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section

/-- Coordinate projection has exactly its finite lp-power expression. -/
theorem pittProj_rpow_eq {q : ℝ} (hq : 1 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)]
    (s : Finset ℕ) (z : SeqLp (ENNReal.ofReal q)) :
    ‖pittProj (ENNReal.ofReal q) s z‖^q = ∑ i ∈ s, |z i|^q := by
  have hq0 : 0 < q := by linarith
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hq' : 0 < (ENNReal.ofReal q).toReal := by rwa [hqr]
  rw [pittProj_eq_sum]
  have E := lp.norm_sum_single hq' (E := fun _ : ℕ => ℝ) (p := ENNReal.ofReal q) (fun i=>z i) s
  simpa only [hqr,Real.norm_eq_abs] using E

/-- Classical Pitt obstruction in the form directly used by block extraction. -/
theorem pitt_block_selection_projection_impossible {p q ε : ℝ} (hq : 1 ≤ q) (hqp : q < p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (T : SeqLp (ENNReal.ofReal p) →L[ℝ] SeqLp (ENNReal.ofReal q))
    (hε : 0 < ε)
    (H : ∀ a b : ℕ, ∃ c d : ℕ, ∃ x : SeqLp (ENNReal.ofReal p),
       a ≤ c ∧ b ≤ d ∧ ‖x‖ ≤ 1 ∧
       (∀ i : ℕ, i < a ∨ c ≤ i → x i = 0) ∧
       ε ≤ ‖pittProj (ENNReal.ofReal q) (Finset.Ico b d) (T x)‖) : False := by
  have hq0 : 0 < q := by linarith
  apply pitt_block_selection_impossible hq hqp T (Real.rpow_pos_of_pos hε q)
  intro a b
  obtain ⟨c,d,x,hc,hd,hx,hxs,hm⟩ := H a b
  refine ⟨c,d,hc,hd,x,hx,hxs,?_⟩
  rw [←pittProj_rpow_eq hq]
  exact Real.rpow_le_rpow hε.le hm hq0.le

#print axioms pittProj_rpow_eq
#print axioms pitt_block_selection_projection_impossible
end
end APSS
