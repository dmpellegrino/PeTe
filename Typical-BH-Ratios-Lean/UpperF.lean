import NetF
import AffineF
import PointF
import UpperEntropyF
namespace TypicalBH
open MeasureTheory Radial Torus Real Filter Finset
set_option maxHeartbeats 600000 in
theorem upperGridF {d : ℕ} (hd : 0 < d) : upperF (d+1) := by
  intro x ε hx he
  filter_upwards [upperEntropyF hd hx he] with m hm
  obtain ⟨r,hr,hr1,hb⟩ := hm
  obtain ⟨G,hG,hg⟩ := netF (CoordF m d) hr hr1
  have hcard : Fintype.card (CoordF m d) = m*d := by simp [CoordF]
  rw [hcard] at hG
  simp only [hcard] at hg
  let Λ := supportF m (d+1)
  let H := heightF (d+1) m
  let c := (1-r^2)^(m*d)
  let s := c*x*√H
  have hc : 0 < c := pow_pos (by nlinarith) _
  have hp : 0 < x := by linarith
  have hs : 0 ≤ s := by unfold s; positivity
  let E := fun y : CoordF m d → Circle =>
    {a : Coeff Λ | s*√(Λ.card:ℝ) < ‖poly Λ (coeffs a) (gaugeF y)‖}
  have hprob : (gaussian (Coeff Λ)).real (⋃ y ∈ G, E y) ≤ ε := by
    refine (measureReal_biUnion_finset_le G E).trans ?_
    have eq (y) : (gaussian (Coeff Λ)).real (E y) = exp (-(s^2)) :=
      pointF (m := m) (n := d+1) (gaugeF y) hs
    simp only [eq,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hG) (exp_pos _).le).trans hb
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hprob
  intro a ha
  change x*√((Λ.card:ℝ)*H) < supDisc Λ (coeffs a) at ha
  rw [supBoundary] at ha
  obtain ⟨z,hz⟩ := exists_lt_of_lt_ciSup ha
  obtain ⟨y,hy⟩ := gaugeNormF (coeffs a) z
  rw [hy] at hz
  obtain ⟨w,hw,hbound⟩ := hg (fun v => poly Λ (coeffs a) (gaugeF v)) (affineF (coeffs a)) y
  refine Set.mem_iUnion₂.mpr ⟨w,hw,?_⟩
  change s*√(Λ.card:ℝ) < ‖poly Λ (coeffs a) (gaugeF w)‖
  refine lt_of_eq_of_lt ?_ ((mul_lt_mul_of_pos_left hz hc).trans_le hbound)
  unfold s
  rw [sqrt_mul (by positivity : 0 ≤ (Λ.card:ℝ))]
  ring
#print axioms upperGridF
end TypicalBH
