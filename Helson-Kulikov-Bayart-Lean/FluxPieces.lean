import FluxJoin
import FluxHoles

noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology
open scoped Real

theorem flux_empty : FluxAt ∅ := by
  intro c hc
  refine ⟨fun _ => 0,fun _ => 0,contDiff_const,contDiff_const,?_,?_⟩
  · intro z _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    unfold tauWeight
    positivity
  · simpa [hypMass, isoTarget] using hc

theorem flux_finite {ι : Type*} (s : Finset ι) (K : ι → Set ℂ)
    (hk : ∀ i ∈ s, IsCompact (K i)) (hs : ∀ i ∈ s, K i ⊆ Metric.ball (0:ℂ) 1)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (K i) (K j))
    (hf : ∀ i ∈ s, FluxAt (K i)) : FluxAt (⋃ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using flux_empty
  | @insert i s hi ih =>
    have h (j) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have e := Finset.mem_insert_self i s
    rw [Finset.set_biUnion_insert]
    apply flux_union (hk i e) (s.isCompact_biUnion fun j hj => hk j (h j hj))
      (hs i e) (iUnion₂_subset fun j hj => hs j (h j hj)) _ (hf i e)
    · exact ih (fun j hj => hk j (h j hj)) (fun j hj => hs j (h j hj))
        (fun j hj k hk' => hd j (h j hj) k (h k hk')) (fun j hj => hf j (h j hj))
    · exact disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
        hd i e j (h j hj) (fun hij => hi (hij.symm ▸ hj))

theorem flux_collar {K : Set ℂ} (hk : IsCompact K) {R : ℝ} (hr : 0 < R) (hu : R < 1)
    (hs : K ⊆ sqDisk (R^2)) {a : ℝ} (ha : a < R^2)
    (hc : ∀ z : ℂ, a < ‖z‖^2 → ‖z‖^2 ≤ R^2 → z ∈ K) : FluxAt K := by
  have he : sqDisk (R^2) = Metric.closedBall (0:ℂ) R := by
    ext z
    rw [Metric.mem_closedBall,dist_zero_right]
    exact sq_le_sq₀ (norm_nonneg z) hr.le
  apply flux_remove_holes (he.symm ▸ isCompact_closedBall (0:ℂ) R)
    (by rw [he]; exact Metric.closedBall_subset_ball hu) hk hs
  · have sub : closure (sqDisk (R^2) \ K) ⊆ {z : ℂ | ‖z‖^2 ≤ a} := by
      apply closure_minimal _ (isClosed_le (continuous_norm.pow 2) continuous_const)
      exact fun z hz => le_of_not_gt fun h => hz.2 (hc z h hz.1)
    have ho : {z : ℂ | ‖z‖^2 < R^2} ⊆ interior (sqDisk (R^2)) :=
      interior_maximal (t := {z : ℂ | ‖z‖^2 < R^2}) (fun z hz => (show ‖z‖^2 ≤ R^2 from le_of_lt hz)) (isOpen_lt (continuous_norm.pow 2) continuous_const)
    exact fun z hz => ho (lt_of_le_of_lt (sub hz) ha)
  · intro c h
    obtain ⟨X,Y,cx,cy,hw,e⟩ := circle_flux hr hu
    exact ⟨X,Y,cx,cy,hw,h.trans_eq e.symm⟩

#print axioms flux_empty
#print axioms flux_finite
#print axioms flux_collar
end Helson
