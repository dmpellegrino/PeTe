import RosWeightedMainV48
open scoped ENNReal
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : Type) [RCLike K]
def minDimension (P : ℕ → Prop) : WithTop ℕ := by
  classical
  exact if ∃ N, P N then ((sInf {N : ℕ | P N} : ℕ) : WithTop ℕ) else ⊤
def minDimX {n : ℕ} (w : Fin n → ℝ) (d : ℝ) : WithTop ℕ :=
  minDimension (fun N => Fits p (K:=K) w d N)
def minDimY {n : ℕ} (w : Fin n → ℝ) (d : ℝ) : WithTop ℕ :=
  minDimension (fun N => FitsY p (K:=K) w d N)
theorem minDimension_coe (P : ℕ → Prop) (h : ∃ N, P N) :
    minDimension P = ((sInf {N : ℕ | P N} : ℕ) : WithTop ℕ) := by
  simp [minDimension,h]
theorem minDimension_eq_top (P : ℕ → Prop) :
    minDimension P = ⊤ ↔ ¬ ∃ N, P N := by
  unfold minDimension
  split <;> simp_all
theorem minDimension_le (P : ℕ → Prop) {N : ℕ} (h : P N) :
    minDimension P ≤ (N : WithTop ℕ) := by
  rw [minDimension_coe P ⟨N,h⟩]
  exact_mod_cast (Nat.sInf_le h : sInf {N : ℕ | P N} ≤ N)
theorem minDimension_attained (P : ℕ → Prop) {N : ℕ}
    (h : minDimension P = (N : WithTop ℕ)) : P N := by
  by_cases hex : ∃ N, P N
  · rw [minDimension_coe P hex] at h
    have hh : sInf {N : ℕ | P N} = N := by exact_mod_cast h
    rw [← hh]
    exact Nat.sInf_mem hex
  · simp [minDimension,hex] at h
theorem minDimension_spec (P : ℕ → Prop) (h : ∃ N, P N) :
    ∃ N : ℕ, minDimension P = (N : WithTop ℕ) ∧ P N ∧ ∀ M : ℕ, P M → N ≤ M := by
  refine ⟨sInf {N : ℕ | P N},minDimension_coe P h,Nat.sInf_mem h,?_⟩
  intro M hM
  exact Nat.sInf_le hM
#print axioms minDimension_eq_top
#print axioms minDimension_attained
#print axioms minDimension_spec
end
end RosWeighted
