import RosJSCalc
import RosSigns
import RosRows
import RosKh
open scoped ENNReal
namespace RosJS
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
theorem johnson_schechtman (hp : 2 < p.toReal) : RosMain.JS p := by
  obtain ⟨B,hB,kh⟩ := RosKh.real p.toReal (by linarith)
  intro D hD
  have hd : 0 < D := by linarith
  let A := B * D^p.toReal
  have ha : 0 < A := by unfold A; positivity
  refine ⟨min (1/(2*A)^2) (1/(2*A)),by positivity,?_⟩
  intro n N hn w hw hw' hf
  obtain ⟨T,hT⟩ := RosJSCalc.normalize hf
  have h1 := RosSigns.signs hp hw T (fun x => (hT x).1) (kh n)
  have h2 := RosRows.rows hp hw hw' hd.le T (fun x => (hT x).2)
  apply RosJSCalc.split (by positivity) (by positivity) hw ha
  unfold A
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hB.le)

theorem lower (hp : 2 < p.toReal) {D : ℝ} (hd : 1 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ n N : ℕ, 0 < n → ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      RosMain.Fits p ℝ n N w D ∨ RosMain.Fits p ℂ n N w D →
      c * RosUpper.target p.toReal w n ≤ N :=
  RosMain.lower p hp (johnson_schechtman hp) hd
#print axioms johnson_schechtman
#print axioms lower
end RosJS
