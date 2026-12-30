import BoundedAverage
import PoissonConvolution

noncomputable section
namespace Helson
open MeasureTheory
open scoped Real

variable {n : ℕ} {s C : ℝ}

def TorusInvariant (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ t u : Fin n → ℝ, (∀ i, Complex.exp (t i * Complex.I) = Complex.exp (u i * Complex.I)) →
    f t = f u

theorem torus_head {f : (Fin (n+1) → ℝ) → ℝ} (hf : TorusInvariant f)
    (t : Fin n → ℝ) : Function.Periodic (fun a : ℝ => f (Fin.cons a t)) (2*π) := by
  intro a
  apply hf
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  | succ i => simp

theorem torus_integrated {f : (Fin (n+1) → ℝ) → ℝ} (hf : TorusInvariant f) (ν : Measure ℝ) :
    TorusInvariant (fun t : Fin n → ℝ => ∫ a, f (Fin.cons a t) ∂ν) := by
  intro t u ht
  apply integral_congr_ae
  filter_upwards with a
  apply hf
  intro i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simpa using ht i

/-- Combine the two angles in the first coordinate while keeping the
other coordinates fixed. -/
theorem combine_head (hs : 0 < s) {f : (Fin (n+1) → ℝ) → ℝ}
    (cf : Continuous f) (bf : ∀ t, ‖f t‖ ≤ C) (hf : TorusInvariant f)
    (t : Fin n → ℝ) :
    (∫ a, ∫ v, f (Fin.cons a t + v) ∂angleLaw (n+1) s ∂angleMeasure s) =
    ∫ u : Fin n → ℝ, ∫ a, f (Fin.cons a (t+u)) ∂angleMeasure (s+s) ∂angleLaw n s := by
  letI := angle_probability hs
  letI := angle_law_probability n hs
  letI := angle_law_probability (n+1) hs
  let F := fun (x : ℝ × (Fin n → ℝ)) (b : ℝ) => f (Fin.cons (x.1+b) (t+x.2))
  have cF : Continuous (Function.uncurry F) := by
    apply cf.comp
    exact cons_cont (continuous_fst.fst.add continuous_snd) (continuous_const.add continuous_fst.snd)
  obtain ⟨cG,bG⟩ := bounded_param (angleMeasure s) F cF (C := C) (fun x b => bf _)
  let G := fun a u => ∫ b, F (a,u) b ∂angleMeasure s
  have hi : Integrable (Function.uncurry G) ((angleMeasure s).prod (angleLaw n s)) :=
    bounded_cont_int cG bG
  have h (a : ℝ) : (∫ v, f (Fin.cons a t + v) ∂angleLaw (n+1) s) =
      ∫ u, G a u ∂angleLaw n s := by
    have hv : Integrable (fun v => f (Fin.cons a t + v)) (angleLaw (n+1) s) :=
      bounded_cont_int (cf.comp (continuous_const.add continuous_id)) (fun _ => bf _)
    rw [(angle_split hs _ hv).2]
    simp only [cons_add_vec, G, F]
  simp_rw [h]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with u
  exact poisson_convolution hs (fun a => f (Fin.cons a (t+u)))
    (cf.comp (cons_cont continuous_id continuous_const)) (torus_head hf (t+u))

#print axioms torus_head
#print axioms torus_integrated
#print axioms combine_head
end Helson
