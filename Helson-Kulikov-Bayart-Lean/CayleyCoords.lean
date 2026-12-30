import CayleyArea
noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology
open scoped Real

def xyF (G : ℂ → ℝ) (y x : ℝ) := G (xy (y,x))
def xyD (G : ℂ → ℝ) (w : ℂ) (y x : ℝ) := fderiv ℝ G (xy (y,x)) w

theorem xy_cont {G : ℂ → ℝ} (cg : ContDiff ℝ 1 G) :
    Continuous (xyF G).uncurry :=
  cg.continuous.comp Complex.equivRealProdCLM.symm.continuous

theorem xy_contD {G : ℂ → ℝ} (cg : ContDiff ℝ 1 G) (w : ℂ) :
    Continuous (xyD G w).uncurry :=
  ((cg.continuous_fderiv le_rfl).clm_apply (continuous_const (y := w))).comp
    Complex.equivRealProdCLM.symm.continuous

theorem xy_repr (y x : ℝ) : xy (y,x) = y + x * Complex.I := by
  exact (Complex.re_add_im (xy (y,x))).symm

theorem xy_dx {G : ℂ → ℝ} (cg : ContDiff ℝ 1 G) (y x : ℝ) :
    HasDerivAt (xyF G y) (xyD G Complex.I y x) x := by
  have h : HasDerivAt (fun t => xy (y,t)) Complex.I x := by
    simp_rw [xy_repr]
    simpa using (((hasDerivAt_id' x).ofReal_comp.mul_const Complex.I).const_add (y:ℂ))
  exact ((cg.differentiable le_rfl _).hasFDerivAt).comp_hasDerivAt x h

theorem xy_dy {G : ℂ → ℝ} (cg : ContDiff ℝ 1 G) (y x : ℝ) :
    HasDerivAt (fun j => xyF G j x) (xyD G 1 y x) y := by
  have h : HasDerivAt (fun t => xy (t,x)) 1 y := by
    simp_rw [xy_repr]
    simpa using ((hasDerivAt_id' y).ofReal_comp.add_const ((x:ℂ)*Complex.I))
  exact ((cg.differentiable le_rfl _).hasFDerivAt).comp_hasDerivAt y h

theorem xy_levels {G : ℂ → ℝ} (cg : ContDiff ℝ 1 G) {c d l u : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hb : ∀ z : ℂ, 0 < z.re → G z ≠ 0 → z.re ∈ Ioo c d ∧ z.im ∈ Ioo l u) :
    ∀ᵐ t : ℝ, 0 < t →
      2*√π*isoTarget (halfMass (halfLevel (stripBox c d l u) (xyF G) t)) ≤
        deriv (stripVariation (stripBox c d l u) (xyF G) (xyD G Complex.I) (xyD G 1)) t := by
  apply half_plane_general hc (xy_cont cg) (xy_contD cg _) (xy_contD cg _) (xy_dx cg) (xy_dy cg)
  · intro y hy
    constructor
    · exact le_of_not_gt fun h => lt_irrefl l (hb (xy (y,l)) (hc.trans hy.1) h.ne').2.1
    exact le_of_not_gt fun h => lt_irrefl u (hb (xy (y,u)) (hc.trans hy.1) h.ne').2.2
  · exact fun x _ => le_of_not_gt fun h => lt_irrefl c (hb (xy (c,x)) hc h.ne').1.1
  intro x _
  exact le_of_not_gt fun h => lt_irrefl d (hb (xy (d,x)) hd h.ne').1.2

#print axioms xy_levels
end Helson
