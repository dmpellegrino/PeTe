import FiberA
import CasesA
namespace TypicalBH
open MeasureTheory ProbabilityTheory Real Torus Radial TypicalBH.Small
noncomputable section
variable {n m : ℕ} {Λ Γ : Finset (Fin n → ℕ)} [Nonempty ↥Λ] [Nonempty ↥Γ]

def pairLaw := complexGaussian.prod complexGaussian
instance : IsProbabilityMeasure pairLaw := by unfold pairLaw; infer_instance

lemma pairTail {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    pairLaw.real {u | ‖u.1 * u.2‖ ≤ x} ≤ 2*x^2*log (exp 1/x) := by
  apply lemma310_gaussian measurable_fst measurable_snd _ _ _ hx hx1
  · exact indepFun_prod (measurable_id (α := ℂ)) (measurable_id (α := ℂ))
  · simp [pairLaw]
  · simp [pairLaw]

theorem pairReduction (hm : 0 < m) (hn : 3 ≤ Λ.card)
    (hd : (Λ.card:ℝ)^(1/(m:ℝ)) ≤ 2)
    (p q : ↥Λ)
    (hc : ∀ a : ↥Λ → ℂ, 1 < ratio m a → energy a ≤ 2*(Λ.card:ℝ) →
      ‖a p * a q‖ ≤ 2*(Λ.card:ℝ)*((Λ.card:ℝ)^(1/(m:ℝ))-1))
    (hg : (Γ.card:ℝ) = (Λ.card:ℝ)-2)
    (f : (ℂ × ℂ) × Coeff Γ → Coeff Λ) (h : ℂ × ℂ → T n → ℂ)
    (hf : Measurable f) (fp : ∀ x, f x p = x.1.1) (fq : ∀ x, f x q = x.1.2)
    (ha : ∀ u b z, poly Λ (coeffs (f (u,b))) z = h u z + poly Γ (coeffs b) z)
    (hl : (pairLaw.prod (gaussian (Coeff Γ))).map f = gaussian (Coeff Λ)) :
    let x := 2*(Λ.card:ℝ)*((Λ.card:ℝ)^(1/(m:ℝ))-1)
    sphereTail Λ m 1 ≤ 2 * exp (-(exp (-12)/3 * (Λ.card:ℝ))) *
      pairLaw.real {u | ‖u.1 * u.2‖ ≤ x} := by
  intro x
  let ν := gaussian (Coeff Λ)
  let A := {a : Coeff Λ | 1 < ratio m (coeffs a)}
  let H := {a : Coeff Λ | energy (coeffs a) ≤ 2*Λ.card}
  let B := {u : ℂ × ℂ | ‖u.1 * u.2‖ ≤ x}
  have hb : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have he : MeasurableSet (A ∩ H) := by
    refine (measurableSet_lt measurable_const ((measurableRatio Λ m).comp measurable_coeffs)).inter ?_
    exact measurableSet_le (show Measurable (fun a : Coeff Λ => energy (coeffs a)) by
      unfold energy coeffs; fun_prop) measurable_const
  have hj := jointSmall (μ := pairLaw) (fun t => coeffs (f t)) h ha hm
    (by exact_mod_cast hn) hd hg hb (f ⁻¹' (A ∩ H)) (hf he) (by
      intro t ht
      refine ⟨?_, ht⟩
      have ht' := hc (coeffs (f t)) ht.1 ht.2
      unfold coeffs at ht'
      rw [fp, fq] at ht'
      exact ht')
  have hj' : ν.real (A ∩ H) ≤ exp (-(exp (-12)/3 * (Λ.card:ℝ))) * pairLaw.real B := by
    change (gaussian (Coeff Λ)).real _ ≤ _
    unfold Measure.real
    rw [← hl, Measure.map_apply hf he]
    exact hj
  have eq : ν.real (A ∩ H) = ν.real A * ν.real H :=
    (congrArg ENNReal.toReal (ratio_energy_event (Λ := Λ) hm 1 (2*Λ.card))).trans
      ENNReal.toReal_mul
  have half : 1/2 ≤ ν.real H := radiusHalf hn
  unfold sphereTail Measure.real
  rw [← lemma33b hm]
  change ν.real A ≤ 2 * exp (-(exp (-12)/3 * (Λ.card:ℝ))) * pairLaw.real B
  linarith only [eq,hj',mul_le_mul_of_nonneg_left half (measureReal_nonneg (μ := ν) (s := A))]
#print axioms pairTail
#print axioms pairReduction
end
end TypicalBH

