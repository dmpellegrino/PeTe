import Helson

noncomputable section
namespace Helson
open MeasureTheory

theorem angle_cons {s : ℝ} (hs : 0 < s) (n : ℕ) :
    MeasurePreserving (fun tu : ℝ × (Fin n → ℝ) => (Fin.cons tu.1 tu.2 : Fin (n+1) → ℝ))
      ((angleMeasure s).prod (angleLaw n s)) (angleLaw (n+1) s) := by
  letI := angle_probability hs
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : MeasurePreserving e (angleLaw (n+1) s) ((angleMeasure s).prod (angleLaw n s)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => angleMeasure s) 0
  have h : (fun tu : ℝ × (Fin n → ℝ) => (Fin.cons tu.1 tu.2 : Fin (n+1) → ℝ)) = e.symm := by
    funext tu
    exact (Fin.insertNth_zero' tu.1 tu.2).symm
  rw [h]
  exact he.symm e

#print axioms angle_cons
end Helson
