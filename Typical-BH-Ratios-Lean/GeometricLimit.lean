import Ratios
namespace TypicalBH
open Torus MeasureTheory Filter Topology Finset
noncomputable section
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

theorem geometricLimit {n : ℕ} (m : ℕ) (u : T n) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ => ∫ z : T 1,
      (∏ j, ∑ l ∈ Finset.range k, ((r:ℂ)*(u j:ℂ)*(z 0:ℂ))^l) *
        (starRingEnd ℂ) ((z 0:ℂ)^m) ∂μ 1) atTop
      (𝓝 (∫ z : T 1, (∏ j, (1-(r:ℂ)*(u j:ℂ)*(z 0:ℂ))⁻¹) *
        (starRingEnd ℂ) ((z 0:ℂ)^m) ∂μ 1)) := by
  have hn (j : Fin n) (z : T 1) : ‖(r:ℂ)*(u j:ℂ)*(z 0:ℂ)‖ = r := by
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  refine tendsto_integral_of_dominated_convergence (fun _ => ((1-r)⁻¹)^n)
    (fun k => Continuous.aestronglyMeasurable (by fun_prop)) (integrable_const _) ?_ ?_
  · intro k
    filter_upwards with z
    rw [norm_mul, RCLike.norm_conj, norm_pow, Circle.norm_coe, one_pow, mul_one, norm_prod]
    calc
      _ ≤ ∏ _j : Fin n, (1-r)⁻¹ := by
        apply prod_le_prod (fun _ _ => norm_nonneg _)
        intro j _
        refine (norm_sum_le _ _).trans ?_
        simp only [norm_pow, hn]
        exact ((summable_geometric_of_lt_one hr.le hr1).sum_le_tsum _ (fun _ _ => pow_nonneg hr.le _)).trans_eq
          (hasSum_geometric_of_lt_one hr.le hr1).tsum_eq
      _ = _ := by simp
  · filter_upwards with z
    apply Tendsto.mul _ tendsto_const_nhds
    apply tendsto_finsetProd
    intro j _
    exact (hasSum_geometric_of_norm_lt_one ((hn j z).trans_lt hr1)).tendsto_sum_nat
#print axioms geometricLimit
end
end TypicalBH
