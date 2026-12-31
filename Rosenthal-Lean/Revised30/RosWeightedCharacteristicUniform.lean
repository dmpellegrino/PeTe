import RosWeightedActualCharacteristic
open Finset
namespace RosWeighted
noncomputable section

theorem characteristic_parameters (p B C δ : ℝ) (hp : 2 < p) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ a c : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < c ∧
      ∀ V P : ℝ, 0 ≤ V → V ≤ B → 0 ≤ P → P ≤ c →
      (5/4)*a^2*V+(3+V/4)*a^(2-p)*(C*P) ≤ δ := by
  let a := min 1 (δ/(5*(B+1)))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have haδ : a ≤ δ/(5*(B+1)) := min_le_right _ _
  let D := (3+B/4)*a^(2-p)*C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let c := δ/(2*(D+1))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨a,c,ha,ha1,hc,?_⟩
  intro V P hV hVB hP hPc
  have h1 : (5/4)*a^2*V ≤ δ/2 := by
    have hsq : a^2 ≤ a := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right hsq hV
    have h3 := mul_le_mul_of_nonneg_left hVB ha.le
    have h4 := (le_div_iff₀ (by positivity : 0 < 5*(B+1))).mp haδ
    nlinarith
  have h2 : (3+V/4)*a^(2-p)*(C*P) ≤ δ/2 := by
    have hpt : (3+V/4)*a^(2-p)*(C*P) ≤ D*P := by
      dsimp [D]
      calc
        _ ≤ (3+B/4)*a^(2-p)*(C*P) := by
          gcongr
        _ = _ := by ring
    refine hpt.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hPc hD
    have h4 : D*c ≤ δ/2 := by
      dsimp [c]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < 2*(D+1))).mpr
      nlinarith
    exact h3.trans h4
  linarith

theorem real_characteristic_uniform (p t δ : ℝ) (hp : 2 < p) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
        (v : I → X → ℝ) (s : X) (V P : ℝ),
        V = (∑ i, finiteMean (fun x => (v i x)^2)) →
        P = (∑ i, finiteMean (fun x => |v i x|^p)) → V ≤ 1 → P ≤ c →
        ‖(∑ ω : RealPhaseSpace I X, Complex.exp (((t*realPhaseRow v ω s:ℝ):ℂ)*Complex.I))/
          (Fintype.card (RealPhaseSpace I X):ℂ) - (Real.exp (-t^2*V/2):ℂ)‖ ≤ δ := by
  obtain ⟨a,c,ha,ha1,hc,h⟩ := characteristic_parameters p (t^2) (|t|^p) δ hp (sq_nonneg _) (by positivity) hδ
  refine ⟨c,hc,?_⟩
  intro I X _ _ _ _ _ v s V P hV hP hV1 hPc
  have hV0 : 0 ≤ V := by rw [hV]; exact sum_nonneg fun i _ => finiteMean_nonneg _ (fun x => sq_nonneg _)
  have hP0 : 0 ≤ P := by rw [hP]; exact sum_nonneg fun i _ => finiteMean_nonneg _ (fun x => by positivity)
  exact (real_row_characteristic v s t p a V P hp ha ha1 hV hP).trans
    (h (t^2*V) P (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hV1 (sq_nonneg t)]) hP0 hPc)

theorem complex_characteristic_uniform (p δ : ℝ) (t : ℂ) (hp : 2 < p) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
        (v : I → X → ℂ) (s : X) (V P : ℝ),
        V = (∑ i, finiteMean (fun x => ‖v i x‖^2)) →
        P = (∑ i, finiteMean (fun x => ‖v i x‖^p)) → V ≤ 1 → P ≤ c →
        ‖(∑ ω : PhaseSpace I X, Complex.exp ((((t*phaseRow v ω s).re:ℝ):ℂ)*Complex.I))/
          (Fintype.card (PhaseSpace I X):ℂ) - (Real.exp (-‖t‖^2*V/4):ℂ)‖ ≤ δ := by
  obtain ⟨a,c,ha,ha1,hc,h⟩ := characteristic_parameters p (‖t‖^2/2) (‖t‖^p) δ hp (by positivity) (by positivity) hδ
  refine ⟨c,hc,?_⟩
  intro I X _ _ _ _ _ v s V P hV hP hV1 hPc
  have hV0 : 0 ≤ V := by rw [hV]; exact sum_nonneg fun i _ => finiteMean_nonneg _ (fun x => sq_nonneg _)
  have hP0 : 0 ≤ P := by rw [hP]; exact sum_nonneg fun i _ => finiteMean_nonneg _ (fun x => by positivity)
  exact (complex_row_characteristic v s t p a V P hp ha ha1 hV hP).trans
    (h (‖t‖^2/2*V) P (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hV1 (show 0 ≤ ‖t‖^2/2 by positivity)]) hP0 hPc)

#print axioms real_characteristic_uniform
#print axioms complex_characteristic_uniform
end
end RosWeighted
