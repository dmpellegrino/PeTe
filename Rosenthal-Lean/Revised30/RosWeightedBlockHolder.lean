import RosWeightedRankNormalized
import RosWeightedDyadicSums
import Mathlib.Analysis.MeanInequalities
open Finset
namespace RosWeighted

/-- Hölder step in the large-entry estimate, with block size b, block
length L/M and p-moment P. -/
theorem block_holder {I : Type} (S : Finset I) (p : ℝ) (hp : 1 < p)
    (b L P : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hL : ∀ i, 0 ≤ L i)
    (hP : ∀ i, 0 ≤ P i) :
    ∑ i ∈ S, (b i)^(1/(p/(p-1)))*(L i*P i)^(1/p) ≤
      (∑ i ∈ S, P i)^(1/p) *
      (∑ i ∈ S, b i*(L i)^(1/(p-1)))^(1/(p/(p-1))) := by
  let q := p/(p-1)
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := div_pos hp0 (by linarith)
  have hpq : p.HolderConjugate q := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hp,?_⟩
    dsimp [q]
    field_simp
    <;> ring
  let f : I → ℝ := fun i => (P i)^(1/p)
  let g : I → ℝ := fun i => (b i)^(1/q)*(L i)^(1/p)
  have hf : ∀ i ∈ S, 0 ≤ f i := fun i _ => Real.rpow_nonneg (hP i) _
  have hg : ∀ i ∈ S, 0 ≤ g i := fun i _ => mul_nonneg (Real.rpow_nonneg (hb i) _) (Real.rpow_nonneg (hL i) _)
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S hpq hf hg
  have hf' (i : I) : (f i)^p = P i := by
    dsimp [f]
    rw [one_div,Real.rpow_inv_rpow (hP i) hp0.ne']
  have hg' (i : I) : (g i)^q = b i*(L i)^(1/(p-1)) := by
    dsimp [g]
    rw [Real.mul_rpow (Real.rpow_nonneg (hb i) _) (Real.rpow_nonneg (hL i) _),
      one_div, Real.rpow_inv_rpow (hb i) hq0.ne', ← Real.rpow_mul (hL i)]
    congr 2
    dsimp [q]
    field_simp
  have he (i : I) : f i*g i = (b i)^(1/q)*(L i*P i)^(1/p) := by
    dsimp [f,g]
    rw [Real.mul_rpow (hL i) (hP i)]
    ring
  simp_rw [hf',hg',he] at h
  exact h

#print axioms block_holder
end RosWeighted
