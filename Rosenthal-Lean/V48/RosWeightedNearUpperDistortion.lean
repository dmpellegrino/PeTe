import RosWeightedNearUpperMin
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K]
theorem fits_increase (p : ℝ≥0∞) [Fact (1 ≤ p)] {n N : ℕ}
    (w : Fin n → ℝ) {d e : ℝ} (hde : d ≤ e) (h : Fits p (K:=K) w d N) :
    Fits p (K:=K) w e N := by
  obtain ⟨a,ha,T,hT⟩ := h
  refine ⟨a,ha,T,fun x => ⟨(hT x).1,(hT x).2.trans ?_⟩⟩
  have hx : 0 ≤ X p w x := (norm_nonneg _).trans (le_max_left _ _)
  gcongr
theorem fitsY_increase (p : ℝ≥0∞) [Fact (1 ≤ p)] {n N : ℕ}
    (w : Fin n → ℝ) {d e : ℝ} (hde : d ≤ e) (h : FitsY p (K:=K) w d N) :
    FitsY p (K:=K) w e N := by
  obtain ⟨a,ha,T,hT⟩ := h
  refine ⟨a,ha,T,fun x => ⟨(hT x).1,(hT x).2.trans ?_⟩⟩
  have hx : 0 ≤ Y p w x := by unfold Y; exact Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _)) _
  gcongr
#print axioms fits_increase
#print axioms fitsY_increase
end
end RosWeighted
