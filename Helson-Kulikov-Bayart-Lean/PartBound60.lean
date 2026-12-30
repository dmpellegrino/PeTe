import PolynomialControl
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n : ℕ} {p κ R : ℝ} {w : Fin n → ℂ}

theorem part_log_bound (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (hw : ∀ j, ‖w j‖ < 1) (hc : centeredAt p (polynomialMarginal p κ P) w)
    (hr : 1 ≤ R) (he : scale (radii w) (diskK w) (1/R) = (log R)^4) :
    let g := polynomialMarginal p κ P
    log (2 + partMass p R (polynomialDensity κ P) g w) ≤
      2 + (4*stabilityConstant 1632)*marginalLoss p g := by
  let g := polynomialMarginal p κ P
  let K := stabilityConstant 1632
  have hk := hp.trans_le hpk
  have cg := poly_marginal_cont hp hk P
  have hg := poly_marginal_nonneg p κ P
  have ng := poly_marginal_mass hp hk P hn
  have hcen (j) : 1-recentered p (g j) (w j) 0 ≤ K * diskDeficit p (recentered p (g j) (w j)) := by
    have ho := order_of_capacity disk_capacity hp hk hu P hn j
    have cuts := original_cut hp (cg j) (hw j) (marginal_cuts_of_levels hp hk P hn j ho)
    exact (marginal_stability_from_cuts hp hpk hu P hn (by norm_num : (1:ℝ) ≤ 1632)
      j (hw j) (hc j) cuts (marginal_expansion hp hpk hu P hn j (hw j) (hc j))).1
  obtain ⟨_,hf⟩ := escape_and_angular hp (fun j => (cg j).measurable) ng hg w hw
    (fun j => recentered_sqrt_mean hp hk P j (hw j)) hcen
  have ha := part_bound hp hr hw (polynomial_cont hk P) (polynomial_nonneg κ P) hn cg hg he
  have hpos : 0 ≤ partMass p R (polynomialDensity κ P) g w :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun z => mul_nonneg
      (integral_nonneg fun _ => orbit_nonneg (polynomial_nonneg κ P) _) (part_pos _ _ _ _ _ _)
  have hl := log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < 2) hpos)
  have hm := (radial_mass_bound hp hk P hn w).trans hf
  dsimp only [g,K] at ha hl hm ⊢
  linarith only [ha,hl,hm]

#print axioms part_log_bound
end Helson
