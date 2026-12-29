import Large
import Evaluation
import Independent
import Mills
import RadialLaw

namespace TypicalBH
open MeasureTheory ProbabilityTheory Real Filter Topology Moments Radial Torus
noncomputable section
variable {n m : ℕ} (Λ : Finset (Fin n → ℕ)) [Nonempty ↥Λ]

omit [Nonempty ↥Λ] in
lemma eval_cov (z w : T n) :
    (∫ a, evaluation Λ z a * evaluation Λ w a ∂gaussian (Coeff Λ)) =
      (Q Λ (z / w)).re / Λ.card := by
  simp_rw [eval_inner]
  rw [gaussianCross, eval_gram]

theorem gridEstimate {L : ℝ} (hL : 1000 ≤ L)
    (hδ : ((4:ℝ)^m)⁻¹ ≤ 1/1024) : gridComparison Λ m L := by
  have hp : 0 < L := by linarith
  refine gridFromLaws hL hδ (fun z => eval_joint Λ z gaussianId) ?_ ?_ (eval_cov Λ)
    Independent.Z Independent.hZ Independent.mz Independent.z0 Independent.z2
    (normalChernoff (Independent.mapZ none)) (measureReal_le_one)
    (Independent.hprod _) (millsGaussian (by positivity))
  · intro z
    simp_rw [eval_inner]
    have hi : Integrable (fun a : Coeff Λ => a) (gaussian (Coeff Λ)) := gaussianId.integrable
    rw [integral_inner hi, gaussianMean, inner_zero_right]
  · intro z
    simp_rw [sq]
    rw [eval_cov]
    have hn : (Λ.card:ℝ) ≠ 0 := by rw [← Fintype.card_coe]; positivity
    simp [Q, div_self hn]

theorem theoremB {d : ℕ → ℕ} (S : ∀ j, Finset (Fin (d j) → ℕ))
    [∀ j, Nonempty ↥(S j)] (hd : ∀ j ≥ 2, ∀ a : ↥(S j), ∑ i, a.val i = j) :
    Tendsto (fun j => (S j).card) atTop atTop ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j => sphereTail (S j) j ε) atTop (𝓝 0) := by
  apply theoremBFromLarge
  intro ε he
  have hb : ∀ᶠ m : ℕ in atTop, 10240000 / (16129 * ε^2 * log 4) ≤ (m:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hb,eventually_ge_atTop 460] with m hs hm
  intro D hD
  obtain ⟨hl,hδ,_⟩ := largeLevel hm hD he hs (L := (m:ℝ)*log 4*D/256) rfl
  exact largeReduction hm he hs (hd m (by omega)) hD (gridEstimate _ hl hδ)

#print axioms eval_cov
#print axioms gridEstimate
#print axioms theoremB
end
end TypicalBH

