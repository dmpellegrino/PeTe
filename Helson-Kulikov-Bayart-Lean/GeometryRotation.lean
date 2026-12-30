import JointDeficit
import RadialComparison
import PoissonPolynomial

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
open scoped Real

variable {n : ℕ} {p κ s : ℝ}

theorem poisson_pair_bound (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) (hs : 0 < s) :
    ‖poissonPair p κ P s‖^2 ≤ heatOverlap p (polynomialDensity κ P) s := by
  have h := radial_pair_sq hp hk hu P hn hs (radial_comparison hp hs hk P)
  rw [poissonPair_norm p κ P hs]
  rwa [abs_of_nonneg (show 0 ≤ radialPair p κ P s from norm_nonneg _)] at h

theorem poisson_interval (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ)
    {R : ℝ} (hr : 1 ≤ R) :
    (∫ s in (1/cutoff R)..1, ‖poissonPair p κ P s‖/s) =
      ∫ s in (1/cutoff R)..1, radialPair p κ P s/s := by
  have hcut : 1 ≤ cutoff R :=
    one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hr)))
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (div_le_self zero_le_one hcut)]
  intro t ht
  have hpos := (one_div_pos.mpr (zero_lt_one.trans_le hcut)).trans_le ht.1
  simp only [poissonPair_norm p κ P hpos]

theorem rotation_of_disk_geometry (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (ho : DiskGeometry p κ n) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let K := stabilityConstant 1632
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (Real.log R)^4 ∧
      (∑ j, ∫ z in escapeSet p (g j) (w j) 4, g j z ∂bergman p) ≤ (4*K)*L ∧
      Real.sqrt (cutoff R) * commonOverlap p (tensorDensity g) ≤ 80 * Real.exp (2*K*L) ∧
      (∫ s in (1/cutoff R)..1, ‖poissonPair p κ P s‖/s) ≤
        5*(4*(L+2*K*L+1)/((1/80)*(1/(20*π))))^(1/4 : ℝ) := by
  have hk := hp.trans_le hpk
  obtain ⟨w,R,hw,hm,hr,he,hf,ha,hb⟩ := regularized_rotation hp hpk hu P hn
    (joint_nonneg hp hk hu ho P hn) (fun _ hs => radial_comparison hp hs.1 hk P)
    (ho _ le_rfl P hn)
  refine ⟨w,R,hw,hm,hr,he,hf,ha,?_⟩
  rw [poisson_interval p κ P hr]
  exact hb

#print axioms poisson_pair_bound
#print axioms poisson_interval
#print axioms rotation_of_disk_geometry
end Helson
