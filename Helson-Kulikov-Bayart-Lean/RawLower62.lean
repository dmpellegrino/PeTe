import Gain62
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem raw_lower62 (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (Z : ℝ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = Z) :
    let q := polynomialDensity κ P
    0 ≤ jointDeficit p q + Z*log Z + (1-Z)*(n*(p/(p-1))) := by
  intro q
  let V := fun y : Fin n → ℂ => ∏ j, diskV p (y j)
  let c := (n:ℝ)*(p/(p-1))
  have hq := polynomial_nonneg κ P
  have iq := joint_cont_integrable hp (polynomial_cont hk P)
  change 0 ≤ -(∫ y, ent (q y) (V y) ∂bergmanLaw n p) - c + Z*log Z + (1-Z)*c
  rcases (show 0 ≤ Z from hn ▸ integral_nonneg hq).eq_or_lt with hz|hz
  · have he := (integral_eq_zero_iff_of_nonneg hq iq).mp (hn.trans hz.symm)
    have e : (∫ y, ent (q y) (V y) ∂bergmanLaw n p) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [he] with y hy
      change q y = 0 at hy
      simp [ent,hy]
    rw [e,← hz]
    linarith
  let Q := normPoly61 κ Z P
  let g := polynomialDensity κ Q
  have hd := disk_joint hp hk hu Q (normPoly61_mass hp hk P hn)
  have ig := joint_ent_integrable hp (polynomial_cont hk Q) (polynomial_nonneg κ Q)
  have eq : (∫ y, ent (q y) (V y) ∂bergmanLaw n p) =
      Z * (∫ y, ent (g y) (V y) ∂bergmanLaw n p) + Z * log Z := by
    calc
      _ = ∫ y, Z * ent (g y) (V y) + q y * log Z ∂bergmanLaw n p := by
        apply integral_congr_ae
        filter_upwards [interior_ae n hp] with y hy
        have hv : 0 < V y := Finset.prod_pos fun j _ => diskV_pos p (hy j)
        have e : g y = q y/Z := normPoly61_density hk hz P y
        by_cases h : q y = 0
        · simp [ent,e,h]
        rw [ent,ent,e,show q y / Z * V y = q y * V y / Z by ring,log_div (mul_ne_zero h hv.ne') hz.ne',← mul_assoc,
          mul_div_cancel₀ _ hz.ne']
        ring
      _ = _ := by
        have hi : Integrable (fun y => ent (g y) (V y)) (bergmanLaw n p) := ig
        rw [integral_add (hi.const_mul Z) (iq.mul_const (log Z)),integral_const_mul,integral_mul_const,hn]
  rw [eq]
  change 0 ≤ -(∫ y, ent (g y) (V y) ∂bergmanLaw n p) - c at hd
  linarith only [mul_nonneg hz.le hd]

#print axioms raw_lower62
end Helson
