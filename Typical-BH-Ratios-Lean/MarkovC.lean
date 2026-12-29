import Ratios
namespace TypicalBH
open Torus MeasureTheory
noncomputable section
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

theorem phaseMarkov {n : ℕ} (f : Circle → ℝ) (hf : Continuous f)
    (hp : ∀ z, 0 ≤ f z) (E : Set (T n)) {c : ℝ} (hc : 0 < c)
    (h : ∀ u ∈ E, 1 ≤ c * (∫ z : T 1, ∏ j, f (u j * z 0) ∂μ 1)) :
    (μ n).real E ≤ c * (∫ u : T n, ∫ z : T 1, ∏ j, f (u j * z 0) ∂μ 1 ∂μ n) := by
  let F : T n × T 1 → ℝ := fun p => ∏ j, f (p.1 j * p.2 0)
  have hF : Continuous F := by unfold F; fun_prop
  have hi : Integrable F ((μ n).prod (μ 1)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let g : T n → ℝ := fun u => c * (∫ z : T 1, F (u,z) ∂μ 1)
  have gi : Integrable g (μ n) := hi.integral_prod_left.const_mul c
  have gp (u : T n) : 0 ≤ g u :=
    mul_nonneg hc.le (integral_nonneg fun z => Finset.prod_nonneg fun j _ => hp _)
  have hs : E ⊆ {u | 1 ≤ g u} := fun u hu => h u hu
  refine (measureReal_mono (μ := μ n) hs).trans ?_
  have hb := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall gp) gi 1
  rw [one_mul] at hb
  exact hb.trans_eq (integral_const_mul c (fun u => ∫ z : T 1, F (u,z) ∂μ 1))
#print axioms phaseMarkov
end
end TypicalBH
