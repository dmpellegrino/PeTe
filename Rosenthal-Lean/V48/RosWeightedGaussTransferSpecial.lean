import RosWeightedGaussTransferApprox
open Finset
namespace RosWeighted
noncomputable section

theorem real_radial_fourier_approx (p H R ε : ℝ) (hp : 2 ≤ p) (hH : 0 ≤ H) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ (S : Finset ℝ) (b : ℝ → ℂ),
      (∀ z : ℝ, ‖∑ t ∈ S, b t * Complex.exp (((t*z:ℝ):ℂ)*Complex.I)‖ ≤ H^p+ε) ∧
      (∀ z : ℝ, |z| ≤ R →
        ‖(∑ t ∈ S, b t * Complex.exp (((t*z:ℝ):ℂ)*Complex.I))-(truncatedNormPower p H z:ℂ)‖ ≤ ε) := by
  have h := radial_fourier_approx (J := Unit) (E := ℝ) (F := ℝ) (fun t z => t*z)
    (by simp) (by intros; ring)
    (fun _ z => z)
    (by intro z; simp [Real.norm_eq_abs,sq_abs])
    (by intro j z; simp [Real.norm_eq_abs])
    (fun t => ⟨fun _ => t,by simp⟩)
    p H R ε hp hH hR hε
  simpa only [Real.norm_eq_abs] using h

def complexCoords (j : Fin 2) (z : ℂ) : ℝ := ![z.re,z.im] j

theorem complex_radial_fourier_approx (p H R ε : ℝ) (hp : 2 ≤ p) (hH : 0 ≤ H) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ (S : Finset ℂ) (b : ℂ → ℂ),
      (∀ z : ℂ, ‖∑ t ∈ S, b t * Complex.exp (((t*z).re:ℂ)*Complex.I)‖ ≤ H^p+ε) ∧
      (∀ z : ℂ, ‖z‖ ≤ R →
        ‖(∑ t ∈ S, b t * Complex.exp (((t*z).re:ℂ)*Complex.I))-(truncatedNormPower p H z:ℂ)‖ ≤ ε) := by
  apply radial_fourier_approx (J := Fin 2) (E := ℂ) (F := ℂ) (fun t z => (t*z).re)
    (by simp) (by simp [add_mul, Complex.add_re])
    complexCoords
  · intro z
    rw [Complex.sq_norm,Complex.normSq_apply,Fin.sum_univ_two]
    simp [complexCoords]
    ring
  · intro j z
    fin_cases j
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z
  · intro t
    refine ⟨![(t:ℂ),-(t:ℂ)*Complex.I],?_⟩
    intro j z
    fin_cases j <;> simp [complexCoords,Complex.mul_re,Complex.mul_im]
  · exact hp
  · exact hH
  · exact hR
  · exact hε

#print axioms real_radial_fourier_approx
#print axioms complex_radial_fourier_approx
end
end RosWeighted
