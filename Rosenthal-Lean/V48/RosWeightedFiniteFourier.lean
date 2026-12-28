import RosWeightedCharacteristicUniform
open Finset
namespace RosWeighted
noncomputable section

theorem simultaneous_threshold {T : Type} (S : Finset T) (good : T → ℝ → Prop)
    (hmono : ∀ t c d, 0 < d → d ≤ c → good t c → good t d)
    (h : ∀ t ∈ S, ∃ c > 0, good t c) :
    ∃ c > 0, ∀ t ∈ S, good t c := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert t S ht ih =>
    obtain ⟨d,hd,hgd⟩ := h t (mem_insert_self _ _)
    obtain ⟨e,he,hge⟩ := ih (fun u hu => h u (mem_insert_of_mem hu))
    refine ⟨min d e,lt_min hd he,?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hmono _ _ _ (lt_min hd he) (min_le_left _ _) hgd
    · exact hmono _ _ _ (lt_min hd he) (min_le_right _ _) (hge u hu)

theorem finite_fourier_approx {T : Type} (S : Finset T) (b f g : T → ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ t ∈ S, ‖f t-g t‖ ≤ ε) :
    ‖(∑ t ∈ S, b t*f t)-(∑ t ∈ S, b t*g t)‖ ≤ ε*(∑ t ∈ S, ‖b t‖) := by
  rw [← sum_sub_distrib,mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro t ht
  rw [← mul_sub,norm_mul,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)

theorem real_finite_fourier_uniform (p δ : ℝ) (hp : 2 < p) (hδ : 0 < δ)
    (S : Finset ℝ) (b : ℝ → ℂ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
        (v : I → X → ℝ) (s : X) (V P : ℝ),
        V = (∑ i, finiteMean (fun x => (v i x)^2)) →
        P = (∑ i, finiteMean (fun x => |v i x|^p)) → V ≤ 1 → P ≤ c →
        ‖(∑ t ∈ S, b t*((∑ ω : RealPhaseSpace I X, Complex.exp (((t*realPhaseRow v ω s:ℝ):ℂ)*Complex.I))/
          (Fintype.card (RealPhaseSpace I X):ℂ))) -
          (∑ t ∈ S, b t*(Real.exp (-t^2*V/2):ℂ))‖ ≤ δ := by
  classical
  let A := ∑ t ∈ S, ‖b t‖
  have hA : 0 ≤ A := sum_nonneg fun t _ => norm_nonneg _
  let ε := δ/(A+1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let good := fun (t : ℝ) (c : ℝ) =>
    ∀ {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
        (v : I → X → ℝ) (s : X) (V P : ℝ),
        V = (∑ i, finiteMean (fun x => (v i x)^2)) →
        P = (∑ i, finiteMean (fun x => |v i x|^p)) → V ≤ 1 → P ≤ c →
        ‖(∑ ω : RealPhaseSpace I X, Complex.exp (((t*realPhaseRow v ω s:ℝ):ℂ)*Complex.I))/
          (Fintype.card (RealPhaseSpace I X):ℂ) - (Real.exp (-t^2*V/2):ℂ)‖ ≤ ε
  have hmono : ∀ t c d, 0 < d → d ≤ c → good t c → good t d := by
    intro t c d hd hdc hg I X _ _ _ _ _ v s V P hV hP hV1 hPd
    exact hg v s V P hV hP hV1 (hPd.trans hdc)
  obtain ⟨c,hc,hgood⟩ := simultaneous_threshold S good hmono
    (fun t _ => real_characteristic_uniform p t ε hp hε)
  refine ⟨c,hc,?_⟩
  intro I X _ _ _ _ _ v s V P hV hP hV1 hPc
  refine (finite_fourier_approx S b _ _ ε hε.le (fun t ht => hgood t ht v s V P hV hP hV1 hPc)).trans ?_
  change δ/(A+1)*A ≤ δ
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < A+1)).mpr
  nlinarith

#print axioms simultaneous_threshold
#print axioms real_finite_fourier_uniform
end
end RosWeighted
