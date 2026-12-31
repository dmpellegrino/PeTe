import RosWeightedSectionPConcentration
import RosWeightedGaussTransferBeta
open Finset
namespace RosWeighted
noncomputable section

def sectionPhaseEquiv (k : ℕ) : (Fin k → Bool) ≃ RealPhaseSpace (Fin k) PUnit where
  toFun ε := (fun _ => Equiv.refl PUnit, fun a => if ε a.1 then 0 else 1)
  invFun w i := if w.2 (i,PUnit.unit) = 0 then true else false
  left_inv ε := by
    funext i
    cases h : ε i <;> simp [h]
  right_inv ω := by
    apply Prod.ext
    · funext i
      ext s
    · funext a
      obtain ⟨i,s⟩ := a
      cases s
      generalize h : ω.2 (i,PUnit.unit) = b
      fin_cases b <;> simp [h]

theorem sectionPhaseEquiv_row {k : ℕ} (u : Fin k → ℝ) (ε : Fin k → Bool) :
    realPhaseRow (fun i (_ : PUnit) => u i) (sectionPhaseEquiv k ε) PUnit.unit = RosKh.S u ε := by
  unfold realPhaseRow RosKh.S
  apply sum_congr rfl
  intro i hi
  change realSign (if ε i then 0 else 1)*u i = RosKh.term u i ε
  cases h : ε i <;> simp [h,realSign,RosKh.term]

theorem section_row_mean_truncation (p H : ℝ) (hp : 0 ≤ p) (hH : 0 < H)
    {k : ℕ} (u : Fin k → ℝ) :
    |sectionRowMean p u - finiteMean (fun ε => truncatedNormPower p H (RosKh.S u ε))|
      ≤ sectionRowMean (p+1) u / H := by
  unfold sectionRowMean finiteMean
  have hc : 0 ≤ (Fintype.card (Fin k → Bool):ℝ) := Nat.cast_nonneg _
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg hc]
  rw [abs_of_nonneg (sum_nonneg fun ε _ => by
    simpa only [Real.norm_eq_abs] using (truncated_power_tail_pointwise p H hp hH (RosKh.S u ε)).1)]
  rw [div_div,mul_comm (Fintype.card _ : ℝ),← div_div]
  have hh := div_le_div_of_nonneg_right (sum_le_sum (s := (univ : Finset (Fin k → Bool))) fun ε _ => by
    simpa only [Real.norm_eq_abs] using (truncated_power_tail_pointwise p H hp hH (RosKh.S u ε)).2) hc
  rwa [← sum_div] at hh

theorem section_row_mean_gaussian (p δ : ℝ) (hp : 2 < p) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (u : Fin k → ℝ),
      ∑ i, u i^2 = 1 → ∑ i, |u i|^p ≤ c →
      |sectionRowMean p u - rosGaussianRealBeta p| ≤ δ := by
  obtain ⟨A,hA,hmean⟩ := section_row_mean_bound (p+1) (by linarith)
  obtain ⟨H₀,hH₀,hG⟩ := real_gaussian_tail_uniform p (δ/3) (by linarith) (by positivity)
  let H := max H₀ (3*A/δ)
  have hH : 0 < H := hH₀.trans_le (le_max_left _ _)
  obtain ⟨c,hc,hCLT⟩ := real_truncated_gaussian_uniform p H (δ/3) hp hH.le (by positivity)
  refine ⟨c,hc,?_⟩
  intro k u hu hpu
  have hT := section_row_mean_truncation p H (by linarith) hH u
  have hT' : |sectionRowMean p u - finiteMean (fun ε => truncatedNormPower p H (RosKh.S u ε))| ≤ δ/3 := by
    refine hT.trans ((div_le_div_of_nonneg_right (hmean k u hu.le) hH.le).trans ?_)
    apply (div_le_iff₀ hH).2
    have hh := le_max_right H₀ (3*A/δ)
    have hh' := (div_le_iff₀ hδ).1 hh
    linarith
  let e := sectionPhaseEquiv k
  have hmeanE : finiteMean (fun ω : RealPhaseSpace (Fin k) PUnit => truncatedNormPower p H (realPhaseRow (fun i _ => u i) ω PUnit.unit))
      = finiteMean (fun ε => truncatedNormPower p H (RosKh.S u ε)) := by
    unfold finiteMean
    rw [← Fintype.card_congr e,← Equiv.sum_comp e (fun ω => truncatedNormPower p H (realPhaseRow (fun i (_ : PUnit) => u i) ω PUnit.unit))]
    simp only [e,sectionPhaseEquiv_row]
  have hV : (1:ℝ) = ∑ i, finiteMean (fun _ : PUnit => (u i)^2) := by
    simp [finiteMean,hu]
  have hP : (∑ i, |u i|^p) = ∑ i, finiteMean (fun _ : PUnit => |u i|^p) := by
    simp [finiteMean]
  have hclt := hCLT (fun i (_ : PUnit) => u i) PUnit.unit 1 (∑ i, |u i|^p) hV hP le_rfl hpu
  rw [hmeanE] at hclt
  have hG' := hG H 1 (le_max_left _ _) (by norm_num) le_rfl
  simp only [Real.one_rpow,mul_one] at hG'
  have he : sectionRowMean p u - rosGaussianRealBeta p =
      (sectionRowMean p u - finiteMean (fun ε => truncatedNormPower p H (RosKh.S u ε))) +
      ((finiteMean (fun ε => truncatedNormPower p H (RosKh.S u ε))) -
        (∫ z, truncatedNormPower p H z ∂rosGaussianReal 1)) +
      ((∫ z, truncatedNormPower p H z ∂rosGaussianReal 1)-rosGaussianRealBeta p) := by ring
  rw [he]
  have hh := abs_add_le
    (sectionRowMean p u - finiteMean (fun ε => truncatedNormPower p H (RosKh.S u ε)))
    ((finiteMean (fun ε => truncatedNormPower p H (RosKh.S u ε))) -
      (∫ z, truncatedNormPower p H z ∂rosGaussianReal 1))
  exact (abs_add_le _ _).trans (by linarith)

#print axioms section_row_mean_gaussian
end
end RosWeighted
