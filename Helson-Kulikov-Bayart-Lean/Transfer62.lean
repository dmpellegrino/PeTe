import Transport62
noncomputable section
namespace Helson
open MeasureTheory Real Finset
variable {n : ℕ} {p : ℝ} {q : (Fin n → ℂ) → ℝ}

theorem ac62 (hp : 1 < p) (cq : Continuous q) (hq : ∀ x, 0 ≤ q x) (S : Finset (Fin n)) :
    ∀ᵐ x ∂bergmanLaw n p, marg61 p q S x = 0 → q x = 0 := by
  let f := fun a : ℝ => if a = 0 then (1:ℝ) else 0
  have mf : Measurable f := by exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const
  have e : (fun x => marg61 p q S x * f (marg61 p q S x)) = fun _ => (0:ℝ) := by
    funext x
    unfold f
    by_cases h : marg61 p q S x = 0 <;> simp [h]
  have h := marg_transport62 hp cq hq S mf (by rw [e]; exact integrable_zero _ _ _)
  have hz := h.2
  rw [e,integral_zero] at hz
  have he := (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (hq x)
    (show 0 ≤ f (marg61 p q S x) by unfold f; split <;> norm_num)) h.1).mp hz
  filter_upwards [he] with x hx
  intro hh
  simpa [f,hh] using hx
end Helson
