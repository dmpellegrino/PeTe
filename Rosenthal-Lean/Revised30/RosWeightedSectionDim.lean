import RosWeightedCostMonotone
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
def SectionFits {n : ℕ} (w : Fin n → ℝ) (D : ℝ) (k : ℕ) : Prop :=
  ∃ V : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ),
    ∀ u, Real.sqrt (∑ i, (u i)^2) ≤ X p w (V u) ∧
      X p w (V u) ≤ D*Real.sqrt (∑ i, (u i)^2)
def sectionDim {n : ℕ} (w : Fin n → ℝ) : ℕ := sSup {k : ℕ | SectionFits p w 2 k}
theorem section_zero {n : ℕ} (w : Fin n → ℝ) (D : ℝ) :
    SectionFits p w D 0 := by
  refine ⟨0,?_⟩
  intro u
  simp [X,RosComplex.lp]
theorem section_bound_by_n {n k : ℕ} (w : Fin n → ℝ) (d : ℝ)
    (h : SectionFits p w d k) : k ≤ n := by
  obtain ⟨V,hV⟩ := h
  have hv : Function.Injective V := by
    intro u v huv
    have hzero : V (u-v) = 0 := by rw [map_sub,huv,sub_self]
    have h := (hV (u-v)).1
    rw [hzero] at h
    have hx : X p w (0 : Fin n → ℝ) = 0 := by simp [X,RosComplex.lp]
    rw [hx] at h
    have hsum : ∑ i, ((u-v) i)^2 = 0 := by
      have hr := Real.sqrt_nonneg (∑ i, ((u-v) i)^2)
      have he := le_antisymm h hr
      have hh := Real.sq_sqrt (sum_nonneg (s:=univ) fun i _ => sq_nonneg ((u-v) i))
      rw [he,zero_pow (by norm_num : 2 ≠ 0)] at hh
      exact hh.symm
    funext i
    have hi := single_le_sum (f := fun j => ((u-v) j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
    rw [hsum] at hi
    simp only [Pi.sub_apply] at hi
    nlinarith
  have hfin := LinearMap.finrank_le_finrank_of_injective hv
  simpa using hfin
theorem sectionDim_attained {n : ℕ} (w : Fin n → ℝ) :
    SectionFits p w 2 (sectionDim p w) := by
  exact Nat.sSup_mem ⟨0,section_zero p w 2⟩ ⟨n,by intro k hk; exact section_bound_by_n p w 2 hk⟩
theorem sectionDim_max {n k : ℕ} (w : Fin n → ℝ) (h : SectionFits p w 2 k) :
    k ≤ sectionDim p w := by
  exact le_csSup ⟨n,by intro j hj; exact section_bound_by_n p w 2 hj⟩ h
theorem sectionDim_upper (hp : 2 < p.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (w : Fin n → ℝ),
      (sectionDim p w : ℝ) ≤ C*((n:ℝ)^(2/p.toReal)+∑ i, (w i)^2) := by
  obtain ⟨C,hC,h⟩ := geom_section_upper p hp
  refine ⟨C*4,by positivity,?_⟩
  intro n w
  obtain ⟨V,hV⟩ := sectionDim_attained p w
  simpa only [show (2:ℝ)^2 = 4 by norm_num] using h (sectionDim p w) n w 2 (by norm_num) V hV
#print axioms section_bound_by_n
#print axioms sectionDim_attained
#print axioms sectionDim_max
#print axioms sectionDim_upper
end
end RosWeighted
