import RankPoisson
noncomputable section
namespace Helson
open Real MeasureTheory
open scoped Classical
variable {n : ℕ} {p R : ℝ} {q : (Fin n → ℂ) → ℝ} {g : Fin n → ℂ → ℝ} {w : Fin n → ℂ}

def radialMass (p : ℝ) (q : (Fin n → ℂ) → ℝ) (g : Fin n → ℂ → ℝ) (w : Fin n → ℂ) :=
  ∑ j, ∫ z in escapeSet p (g j) (w j) 4,
    coordDensity p (orbitMean q) j z * radialTest p (g j z) z ∂bergman p

theorem part_bound (hp : 1 < p) (hr : 1 ≤ R) (hw : ∀ j, ‖w j‖ < 1)
    (cq : Continuous q) (hq : ∀ y, 0 ≤ q y) (nq : ∫ y, q y ∂bergmanLaw n p = 1)
    (cg : ∀ j, Continuous (g j)) (hg : ∀ j z, 0 ≤ g j z)
    (he : scale (radii w) (diskK w) (1/R) = (log R)^4) :
    partMass p R q g w ≤ 1 + radialMass p q g w := by
  apply le_trans _ (add_le_add (rank_budget hw hr he) le_rfl)
  rw [radialMass,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  let A := coordDensity p (orbitMean q) j
  let E := escapeSet p (g j) (w j) 4
  let c := rankWeight R (diskK w j)
  have hm := escape_meas p (cg j).measurable (w j) 4
  have hc : 0 ≤ c := by
    unfold c rankWeight rankCoeff
    have hl := log_nonneg (diskK_ge hw j)
    split <;> positivity
  have ca : Continuous A := slice_continuous hp _ (orbit_cont_mean cq) j
  have cr : Continuous (fun z => radialTest p (g j z) z) := by
    unfold radialTest
    exact (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (sub_nonneg.mpr hp.le))).mul (cg j)
  have ir := (disk_cont_integrable hp (ca.mul cr).continuousOn).indicator hm
  obtain ⟨iv,hv⟩ := rank_integral hp (hw j) j cq hq nq
  have eq : (fun z => A z * parts p R g w j z) =ᵐ[bergman p]
      (fun z => c * (A z * jac (-w j) z) +
        E.indicator (fun x => A x * radialTest p (g j x) x) z) := by
    filter_upwards [disk_interior hp] with z hz
    have h1 : 0 ≤ radialTest p (g j z) z := mul_nonneg
      (rpow_nonneg (by nlinarith [norm_nonneg z]) _) (hg j z)
    have h2 : 0 ≤ rankCoeff (diskK w j) * jac (-w j) z := by
      apply mul_nonneg _ (jac_pos (by rw [norm_neg]; exact hw j) hz.le).le
      unfold rankCoeff
      positivity
    simp only [parts,testPart,max_eq_right h1,max_eq_right h2,E,Set.indicator,c,rankWeight]
    by_cases h : z ∈ escapeSet p (g j) (w j) 4 <;>
      by_cases k : R < diskK w j <;> simp [h,k] <;> ring
  rw [integral_congr_ae eq,integral_add (iv.const_mul c) ir,integral_const_mul,integral_indicator hm]
  exact add_le_add (mul_le_of_le_one_right hc hv) le_rfl

#print axioms part_bound
end Helson
