import RosWeightedFiniteFourier
open Finset
namespace RosWeighted
noncomputable section

theorem complex_finite_fourier_uniform (p δ : ℝ) (hp : 2 < p) (hδ : 0 < δ)
    (S : Finset ℂ) (b : ℂ → ℂ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
        (v : I → X → ℂ) (s : X) (V P : ℝ),
        V = (∑ i, finiteMean (fun x => ‖v i x‖^2)) →
        P = (∑ i, finiteMean (fun x => ‖v i x‖^p)) → V ≤ 1 → P ≤ c →
        ‖(∑ t ∈ S, b t*((∑ ω : PhaseSpace I X, Complex.exp ((((t*phaseRow v ω s).re:ℝ):ℂ)*Complex.I))/
          (Fintype.card (PhaseSpace I X):ℂ))) -
          (∑ t ∈ S, b t*(Real.exp (-‖t‖^2*V/4):ℂ))‖ ≤ δ := by
  classical
  let A := ∑ t ∈ S, ‖b t‖
  have hA : 0 ≤ A := sum_nonneg fun t _ => norm_nonneg _
  let ε := δ/(A+1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let good := fun (t : ℂ) (c : ℝ) =>
    ∀ {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
        (v : I → X → ℂ) (s : X) (V P : ℝ),
        V = (∑ i, finiteMean (fun x => ‖v i x‖^2)) →
        P = (∑ i, finiteMean (fun x => ‖v i x‖^p)) → V ≤ 1 → P ≤ c →
        ‖(∑ ω : PhaseSpace I X, Complex.exp ((((t*phaseRow v ω s).re:ℝ):ℂ)*Complex.I))/
          (Fintype.card (PhaseSpace I X):ℂ) - (Real.exp (-‖t‖^2*V/4):ℂ)‖ ≤ ε
  have hmono : ∀ t c d, 0 < d → d ≤ c → good t c → good t d := by
    intro t c d hd hdc hg I X _ _ _ _ _ v s V P hV hP hV1 hPd
    exact hg v s V P hV hP hV1 (hPd.trans hdc)
  obtain ⟨c,hc,hgood⟩ := simultaneous_threshold S good hmono
    (fun t _ => complex_characteristic_uniform p ε t hp hε)
  refine ⟨c,hc,?_⟩
  intro I X _ _ _ _ _ v s V P hV hP hV1 hPc
  refine (finite_fourier_approx S b _ _ ε hε.le (fun t ht => hgood t ht v s V P hV hP hV1 hPc)).trans ?_
  change δ/(A+1)*A ≤ δ
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < A+1)).mpr
  nlinarith

#print axioms complex_finite_fourier_uniform
end
end RosWeighted
