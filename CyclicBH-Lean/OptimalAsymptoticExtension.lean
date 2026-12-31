import CyclicBH_V07

/-! The optimal uniform nonnegative BH constant has subexponential growth.
The infimum is taken over constants valid in every finite dimension. -/

namespace CyclicBH
open Filter Topology Finset

def admissibleUniformBH (q : ℕ) [NeZero q] (d : ℕ) : Set ℝ :=
  {B | 0 ≤ B ∧ ∀ n : ℕ, BH (cyc q) n d B}

noncomputable def optimalUniformBH (q : ℕ) [NeZero q] (d : ℕ) : ℝ :=
  sInf (admissibleUniformBH q d)

lemma admissibleUniformBH_ge_one (q : ℕ) [NeZero q] {d : ℕ} (hd : 0 < d)
    {B : ℝ} (hB : B ∈ admissibleUniformBH q d) : 1 ≤ B := by
  have h := hB.2 0 (fun _ => 1) (by
    intro p _
    simp [supp]) 1 zero_lt_one (by intro z; simp)
  have hp : 0 < 2 * (d : ℝ) / (d + 1) := by positivity
  apply (Real.rpow_le_rpow_iff (by norm_num) hB.1 hp).mp
  simpa using h

lemma bound_mem_admissibleUniformBH (q : ℕ) [NeZero q] {d : ℕ} (hd : 0 < d) :
    bound q q d ∈ admissibleUniformBH q d :=
  ⟨by unfold bound; positivity, fun n => allDegrees q n d hd⟩

theorem optimalUniformBH_bounds (q : ℕ) [NeZero q] {d : ℕ} (hd : 0 < d) :
    1 ≤ optimalUniformBH q d ∧ optimalUniformBH q d ≤ bound q q d := by
  have hB := bound_mem_admissibleUniformBH q hd
  constructor
  · exact le_csInf ⟨_, hB⟩ (fun _ h => admissibleUniformBH_ge_one q hd h)
  · exact csInf_le ⟨1, fun _ h => admissibleUniformBH_ge_one q hd h⟩ hB

theorem optimalUniformBH_rootLimit (q : ℕ) [NeZero q] :
    Tendsto (fun d : ℕ => optimalUniformBH q d ^ (1 / (d : ℝ))) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ => 1) (h := fun d => bound q q d ^ (1 / (d : ℝ)))
    tendsto_const_nhds (boundRoot q q)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    exact Real.one_le_rpow (optimalUniformBH_bounds q hd).1 (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    obtain ⟨h1, h2⟩ := optimalUniformBH_bounds q hd
    exact Real.rpow_le_rpow (by linarith) h2 (by positivity)

end CyclicBH

#print axioms CyclicBH.admissibleUniformBH_ge_one
#print axioms CyclicBH.bound_mem_admissibleUniformBH
#print axioms CyclicBH.optimalUniformBH_bounds
#print axioms CyclicBH.optimalUniformBH_rootLimit
