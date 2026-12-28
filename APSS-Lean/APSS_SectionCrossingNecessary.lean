import APSS_SectionSuperquadratic
import APSS_SectionEntrySup

open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Every entry is dominated by the operator norm, by coordinate testing. -/
theorem sectionMatrix_entry_le {m n : ℕ} (M : Fin m → Fin n → ℝ)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v) (i : Fin m) (j : Fin n) :
    |M i j| ≤ matrixOperator p q M := by
  classical
  let x : Fin n → ℝ := fun k => if k=j then 1 else 0
  let y : Fin m → ℝ := fun l => if l=i then 1 else 0
  have hx : ∑ k, |x k|^p ≤ 1 := by
    have H (k : Fin n) : |x k|^p = if k=j then 1 else 0 := by
      by_cases h : k=j <;> simp [x,h,Real.zero_rpow hp.ne']
    simp_rw [H]
    simp
  have hy : ∑ l, |y l|^v ≤ 1 := by
    have H (l : Fin m) : |y l|^v = if l=i then 1 else 0 := by
      by_cases h : l=i <;> simp [y,h,Real.zero_rpow hqv.right_pos.ne']
    simp_rw [H]
    simp
  have H := massBilinear_le_operator M hp hqv x y hx hy
  have E : massBilinear M x y = M i j := by
    unfold massBilinear
    simp [x,y,mul_ite]
  rwa [E] at H

/-- All infinite entry moduli are bounded by the extended operator norm. -/
theorem sectionEntrySup_le_norm (M : ℕ → ℕ → ℝ) {p q v : ℝ}
    (hp : 0 < p) (hqv : q.HolderConjugate v) :
    (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |M i j|) ≤ infiniteSectionNorm M p q := by
  apply iSup_le
  intro i
  apply iSup_le
  intro j
  let N := max i j+1
  let i' : Fin N := ⟨i,Nat.lt_succ_of_le (le_max_left i j)⟩
  let j' : Fin N := ⟨j,Nat.lt_succ_of_le (le_max_right i j)⟩
  exact (ENNReal.ofReal_le_ofReal (sectionMatrix_entry_le (fun (i j : Fin N) => M i j) hp hqv i' j')).trans
    (le_iSup (fun N : ℕ => ENNReal.ofReal (matrixOperator p q (fun (i j : Fin N) => M i j))) N)

/-- Almost sure boundedness forces finite expectation of the entry maximum. -/
theorem sectionGaussian_necessary_entry {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v)
    (hfin : ∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) :
    (∫⁻ ω, (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A i j*g i j ω|) ∂μ) < ⊤ := by
  obtain ⟨C,_,hmean⟩ := sectionGaussian_necessary μ A g hg hind hlaw hp hqv hfin
  have H := (sectionGaussian_sufficient μ A g hg hind hlaw hp hqv.lt.le hmean).1
  exact ((lintegral_mono (fun ω => sectionEntrySup_le_norm _ hp hqv)).trans H).trans_lt ENNReal.ofReal_lt_top

#print axioms sectionMatrix_entry_le
#print axioms sectionEntrySup_le_norm
#print axioms sectionGaussian_necessary_entry
end
end APSS
