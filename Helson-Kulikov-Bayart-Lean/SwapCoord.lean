import ProductLog

noncomputable section
namespace Helson
open MeasureTheory

def swapCoord {n : ℕ} (j : Fin n) (x : (Fin n → ℂ) × ℂ) : (Fin n → ℂ) × ℂ :=
  (Function.update x.1 j x.2, x.1 j)

theorem swap_coord_preserving {n : ℕ} {p : ℝ} (hp : 1 < p) (j : Fin n) :
    MeasurePreserving (swapCoord j) ((bergmanLaw n p).prod (bergman p))
      ((bergmanLaw n p).prod (bergman p)) := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  let μ := fun _ : Fin (n+1) => bergman p
  let e : (Fin (n+1) → ℂ) ≃ᵐ ((Fin n → ℂ) × ℂ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0).trans
      MeasurableEquiv.prodComm
  have he : MeasurePreserving e (Measure.pi μ) ((bergmanLaw n p).prod (bergman p)) :=
    Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove μ 0)
  let σ := Equiv.swap (0 : Fin (n+1)) j.succ
  let f := MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl ℂ)
  have hf : MeasurePreserving f (Measure.pi μ) (Measure.pi μ) :=
    measurePreserving_arrowCongr' μ μ σ (MeasurableEquiv.refl ℂ)
      (fun _ => MeasurePreserving.id _)
  have heval (v : Fin (n+1) → ℂ) : e v = (fun i : Fin n => v i.succ, v 0) := by
    change (fun i : Fin n => v ((0 : Fin (n+1)).succAbove i), v 0) = _
    simp
  have hfeval (v : Fin (n+1) → ℂ) (i : Fin (n+1)) : f v i = v (σ i) := by
    change v (σ.symm i) = _
    simp [σ]
  suffices swapCoord j = e ∘ f ∘ e.symm by
    rw [this]
    exact he.comp (hf.comp (he.symm e))
  funext x
  obtain ⟨v,rfl⟩ := e.surjective x
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  simp only [heval, swapCoord, hfeval]
  apply Prod.ext
  · funext i
    by_cases hij : i = j
    · subst i
      simp [σ]
    · simp [Function.update_of_ne hij, σ, Equiv.swap_apply_of_ne_of_ne, hij]
  · simp [σ]

#print axioms swap_coord_preserving
end Helson
