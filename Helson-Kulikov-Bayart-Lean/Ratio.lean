import LogWeight
import EntIntegrable
import ProductLog
import Interior
import Transfer
import Marginals
import Invariance

noncomputable section
namespace Helson
open MeasureTheory Finset

variable {n : ℕ} {p : ℝ} {q : (Fin n → ℂ) → ℝ} {g : Fin n → ℂ → ℝ}

def jointDeficit (p : ℝ) (q : (Fin n → ℂ) → ℝ) :=
  deficit (bergmanLaw n p) q (fun y => ∏ j, diskV p (y j)) (n * (p/(p-1)))

theorem tensor_ac (hm : HasMarginals p q g) (mg : ∀ j, Measurable (g j)) (mq : Measurable q) :
    ∀ᵐ y ∂bergmanLaw n p, 0 < q y → 0 < tensorDensity g y := by
  filter_upwards [marginal_ac hm mg mq] with y hy
  exact fun h => prod_pos fun j _ => hy h j

theorem ratio_identity (hp : 1 < p) (hm : HasMarginals p q g)
    (mq : Measurable q) (hq : ∀ y, 0 ≤ q y) (mg : ∀ j, Measurable (g j)) (hg : ∀ j z, 0 ≤ g j z)
    (iq : Integrable (fun y => ent (q y) (∏ j, diskV p (y j))) (bergmanLaw n p))
    (ig : ∀ j, Integrable (fun z => ent (g j z) (diskV p z)) (bergman p)) :
    Integrable (fun y => q y * Real.log (q y / tensorDensity g y)) (bergmanLaw n p) ∧
    (∫ y, q y * Real.log (q y / tensorDensity g y) ∂bergmanLaw n p) =
      (∑ j, diskDeficit p (g j)) - jointDeficit p q := by
  let F := fun (j : Fin n) (z : ℂ) => Real.log (g j z * diskV p z)
  let H := fun (j : Fin n) (y : Fin n → ℂ) => q y * F j (y j)
  have ht (j : Fin n) : Integrable (H j) (bergmanLaw n p) ∧
      (∫ y, H j y ∂bergmanLaw n p) = ∫ z, ent (g j z) (diskV p z) ∂bergman p :=
    density_transfer (measurable_pi_apply j) (hm j) mq hq (mg j) (hg j)
      (F j) (by unfold F diskV; fun_prop) (ig j)
  have hi (j : Fin n) (_ : j ∈ univ) := (ht j).1
  have he : (fun y => q y * Real.log (q y / tensorDensity g y)) =ᵐ[bergmanLaw n p]
      (fun y => ent (q y) (∏ j, diskV p (y j)) - ∑ j, H j y) := by
    filter_upwards [marginal_ac hm mg mq, interior_ae n hp] with y hy hy'
    exact log_tensor g p _ y (hq y) hy hy'
  have is : Integrable (fun y => ∑ j, H j y) (bergmanLaw n p) := integrable_finset_sum _ hi
  refine ⟨(iq.sub is).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub iq is, integral_finset_sum _ hi]
  simp_rw [fun j => (ht j).2]
  unfold diskDeficit jointDeficit deficit
  rw [sum_sub_distrib, sum_neg_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold diskV
  ring

theorem ratio_bounded (hp : 1 < p) (hm : HasMarginals p q g)
    (mq : Measurable q) (hq : ∀ y, 0 ≤ q y) (mg : ∀ j, Measurable (g j)) (hg : ∀ j z, 0 ≤ g j z)
    (bq : ∃ M : ℝ, ∀ᵐ y ∂bergmanLaw n p, q y ≤ M)
    (bg : ∀ j, ∃ M : ℝ, ∀ᵐ z ∂bergman p, g j z ≤ M) :
    Integrable (fun y => q y * Real.log (q y / tensorDensity g y)) (bergmanLaw n p) ∧
    (∫ y, q y * Real.log (q y / tensorDensity g y) ∂bergmanLaw n p) =
      (∑ j, diskDeficit p (g j)) - jointDeficit p q := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  have hi := disk_log_integrable hp
  apply ratio_identity hp hm mq hq mg hg
  · apply ent_integrable mq hq bq (product_log_integrable n hp hi)
    filter_upwards [interior_ae n hp] with y hy
    exact prod_pos (fun j _ => diskV_pos p (hy j))
  intro j
  apply ent_integrable (mg j) (hg j) (bg j) hi
  filter_upwards [disk_interior hp] with z hz
  exact diskV_pos p hz

#print axioms tensor_ac
#print axioms ratio_identity
#print axioms ratio_bounded
end Helson
