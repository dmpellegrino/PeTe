import RosWeightedGeometricNetGauge
open Finset
namespace RosWeighted
noncomputable section
variable {D E : Type} [Fintype D] [NormedAddCommGroup E] [NormedSpace ℝ E]

def mixedGauge (p : ℝ) (w : D → ℝ) (x : D → E) : ℝ :=
  max (weightedMomentRoot p w x) (weightedMomentRoot 2 w x)

theorem mixedGauge_nonneg (p : ℝ) (w : D → ℝ)
    (hw : ∀ d, 0 ≤ w d) (x : D → E) : 0 ≤ mixedGauge p w x :=
  (weightedMomentRoot_nonneg p w hw x).trans (le_max_left _ _)

theorem mixedGauge_smul (p : ℝ) (hp : 1 ≤ p) (w : D → ℝ) (hw : ∀ d, 0 ≤ w d)
    (c : ℝ) (x : D → E) : mixedGauge p w (c • x) = ‖c‖ * mixedGauge p w x := by
  unfold mixedGauge
  rw [weightedMomentRoot_smul p (by linarith) w hw,weightedMomentRoot_smul 2 (by norm_num) w hw]
  exact (mul_max_of_nonneg _ _ (norm_nonneg c)).symm

theorem mixedGauge_triangle (p : ℝ) (hp : 1 ≤ p) (w : D → ℝ) (hw : ∀ d, 0 ≤ w d)
    (x y : D → E) : mixedGauge p w (x+y) ≤ mixedGauge p w x+mixedGauge p w y := by
  unfold mixedGauge
  apply max_le
  · exact (weightedMomentRoot_triangle p hp w hw x y).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (weightedMomentRoot_triangle 2 (by norm_num) w hw x y).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem mixedGauge_eq_zero (p : ℝ) (hp : 1 ≤ p) (w : D → ℝ) (hw : ∀ d, 0 < w d)
    (x : D → E) : mixedGauge p w x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h' : weightedMomentRoot p w x ≤ 0 := by
      exact (le_max_left _ _).trans_eq h
    exact (weightedMomentRoot_eq_zero p (by linarith) w hw x).mp
      (le_antisymm h' (weightedMomentRoot_nonneg p w (fun d => (hw d).le) x))
  · intro h
    have h1 := (weightedMomentRoot_eq_zero p (by linarith) w hw x).mpr h
    have h2 := (weightedMomentRoot_eq_zero 2 (by norm_num) w hw x).mpr h
    simp [mixedGauge,h1,h2]

theorem mixedGauge_net [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 ≤ p) (w : D → ℝ)
    (hw : ∀ d, 0 < w d) (rho : ℝ) (hrho : 0 < rho) :
    ∃ N : Finset (D → E), (∀ y ∈ N, mixedGauge p w y ≤ 1) ∧
      (∀ x, mixedGauge p w x ≤ 1 → ∃ y ∈ N, mixedGauge p w (x-y) ≤ rho) ∧
      (N.card : ℝ) ≤ (1+2/rho)^(Fintype.card D*Module.finrank ℝ E) := by
  classical
  letI : Norm (D → E) := ⟨mixedGauge p w⟩
  have core : NormedSpace.Core ℝ (D → E) := {
    norm_nonneg := mixedGauge_nonneg p w (fun d => (hw d).le)
    norm_smul := mixedGauge_smul p hp w (fun d => (hw d).le)
    norm_triangle := mixedGauge_triangle p hp w (fun d => (hw d).le)
    norm_eq_zero_iff := mixedGauge_eq_zero p hp w hw
  }
  let s : NormedAddCommGroup (D → E) := NormedAddCommGroup.ofCore core
  letI : NormedAddCommGroup (D → E) := s
  letI : SeminormedAddCommGroup (D → E) := s.toSeminormedAddCommGroup
  letI : NormedSpace ℝ (D → E) := ⟨fun c x => le_of_eq (mixedGauge_smul p hp w (fun d => (hw d).le) c x)⟩
  have hd : Module.finrank ℝ (D → E) = Fintype.card D*Module.finrank ℝ E := by
    rw [Module.finrank_pi_fintype]
    simp [nsmul_eq_mul]
  obtain ⟨N,hN,hcov,hcard⟩ := geometric_net (E := D → E) 1 rho (by norm_num) hrho
  refine ⟨N,hN,hcov,?_⟩
  simpa only [hd,mul_one] using hcard

#print axioms mixedGauge_net
end
end RosWeighted
