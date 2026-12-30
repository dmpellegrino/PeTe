import TailBudget
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n : ℕ} {p κ R : ℝ} {w : Fin n → ℂ}

def escapeConstant := 114 + 1086*stabilityConstant 1632

theorem escape_absorb {L : ℝ} (hp : 1 < p) (hu : p ≤ 2) (hL : 0 ≤ L) :
    34 + log 81 + (1+6*stabilityConstant 1632)*L +
      (4*(1+270*stabilityConstant 1632)/(p-1)^2)*L ≤
    escapeConstant*(1+L/(p-1)^2) := by
  have hk := stability_pos (by norm_num : (1:ℝ) ≤ 1632)
  have ht : L ≤ L/(p-1)^2 := (le_div_iff₀ (pow_pos (sub_pos.mpr hp) 2)).mpr
    (mul_le_of_le_one_right hL (by nlinarith))
  have hv := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1+6*stabilityConstant 1632)
  rw [div_mul_eq_mul_div]
  unfold escapeConstant
  have he : 4*(1+270*stabilityConstant 1632)*L/(p-1)^2 =
      4*(1+270*stabilityConstant 1632)*(L/(p-1)^2) := by ring
  rw [he]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 81)]

theorem escapeKL (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (hw : ∀ j, ‖w j‖ < 1) (hc : centeredAt p (polynomialMarginal p κ P) w)
    (hr : 1 ≤ R) (he : scale (radii w) (diskK w) (1/R) = (log R)^4) :
    let g := polynomialMarginal p κ P
    (∫ y, escapeW p R g w y ∂polyLaw p κ P) ≤ orbitGain p (polynomialDensity κ P) +
      escapeConstant*(1+marginalLoss p g/(p-1)^2) := by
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
  obtain ⟨hd,hf⟩ := escape_and_angular hp (fun j => (cg j).measurable) ng hg w hw
    (fun j => recentered_sqrt_mean hp hk P j (hw j)) hcen
  have ho := common_overlap_bound hp g (fun j => (cg j).measurable) ng hg w hw hd hr he
  have hb := polynomial_test hp hpk hu P hn hw hr ho
  have h0 := (Finset.sum_nonneg (fun j _ => integral_nonneg (μ :=
    (bergman p).restrict (escapeSet p (g j) (w j) 4)) (hg j))).trans hf
  have h1 := scale_loss_linear h0
  have ha := part_bound hp hr hw (polynomial_cont hk P) (polynomial_nonneg κ P) hn cg hg he
  have hpos : 0 ≤ partMass p R (polynomialDensity κ P) g w :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun z => mul_nonneg
      (integral_nonneg fun _ => orbit_nonneg (polynomial_nonneg κ P) _) (part_pos _ _ _ _ _ _)
  have hl := log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < 2) hpos)
  have hm := (radial_mass_bound hp hk P hn w).trans hf
  have hi := error_split hp hr hw cg hg he
  have ht : (∑ j, innerCost p (g j) (w j)) ≤ (4*(1+270*K)/(p-1)^2)*marginalLoss p g := by
    rw [marginalLoss,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [inner_change hp (cg j).measurable (hw j)]
    exact marginal_tail hp hpk hu P hn j (hw j) (hc j)
  have hK : 0 < K := stability_pos (by norm_num)
  have hL := nonneg_of_mul_nonneg_right h0 (by positivity : 0 < 4*K)
  have hx := escape_absorb hp (hpk.trans hu) hL
  apply hb.trans
  dsimp only [g,K] at h1 ha hl hm hi ht hx ⊢
  linarith only [h1,ha,hl,hm,hi,ht,hx]

#print axioms escapeKL
end Helson
