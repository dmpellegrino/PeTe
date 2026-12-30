import AngleProduct
import SpinSquare

noncomputable section
namespace Helson
open MeasureTheory

variable {n : ℕ} {p s C : ℝ}

theorem angle_convolution (hs : 0 < s) {f : (Fin n → ℝ) → ℝ}
    (cf : Continuous f) (bf : ∀ t, ‖f t‖ ≤ C) (hf : TorusInvariant f) :
    (∫ t, ∫ u, f (t+u) ∂angleLaw n s ∂angleLaw n s) = ∫ t, f t ∂angleLaw n (s+s) := by
  induction n with
  | zero =>
    letI := angle_law_probability 0 hs
    letI := angle_law_probability 0 (add_pos hs hs)
    have he : ∀ t, f t = f 0 := fun t => congrArg f (Subsingleton.elim t 0)
    simp only [he, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  | succ n ih =>
    letI := angle_law_probability (n+1) hs
    letI := angle_law_probability (n+1) (add_pos hs hs)
    letI := angle_probability (add_pos hs hs)
    have hh := bounded_param (angleLaw (n+1) s) (fun t u => f (t+u))
      (cf.comp (continuous_fst.add continuous_snd)) (C := C) (fun _ _ => bf _)
    let F := fun (t : Fin n → ℝ) (a : ℝ) => f (Fin.cons a t)
    have cF : Continuous (Function.uncurry F) := cf.comp (cons_cont continuous_snd continuous_fst)
    obtain ⟨cg,bg⟩ := bounded_param (angleMeasure (s+s)) F cF (C := C) (fun _ _ => bf _)
    rw [(angle_split hs _ (bounded_cont_int hh.1 hh.2)).2,
      (angle_split (add_pos hs hs) f (bounded_cont_int cf bf)).2]
    simp_rw [combine_head hs cf bf hf]
    exact ih cg bg (torus_integrated hf _)

theorem spin_semigroup (hs : 0 < s) {f : (Fin n → ℂ) → ℝ} (cf : Continuous f) :
    angleAvg s (angleAvg s f) = angleAvg (s+s) f := by
  funext y
  let g := fun t => f (spin t y)
  have cg : Continuous g := cf.comp (by unfold spin; fun_prop : Continuous (fun t => spin t y))
  have hg : TorusInvariant g := by
    intro t u h
    apply congrArg f
    funext i
    simp only [spin, h]
  obtain ⟨B,hB⟩ := spin_bound f cf y
  have h := angle_convolution hs cg (C := B) hB hg
  simp only [g, spin_add] at h
  exact h

theorem avg_square (hp : 1 < p) (hs : 0 < s) {f : (Fin n → ℂ) → ℝ} (cf : Continuous f) :
    (∫ y, (angleAvg s f y)^2 ∂bergmanLaw n p) =
    ∫ x : PairSpace n, f x.1 * f (spin x.2 x.1) ∂paired (bergmanLaw n p) (s+s) := by
  simp only [sq]
  rw [avg_adjoint hp hs cf (angleAvg_cont hs cf), spin_semigroup hs cf,
    avg_pair_integral hp (add_pos hs hs) cf cf]

#print axioms angle_convolution
#print axioms spin_semigroup
#print axioms avg_square
end Helson
