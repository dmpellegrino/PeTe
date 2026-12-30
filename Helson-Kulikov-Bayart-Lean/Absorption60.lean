import Partition60
noncomputable section
namespace Helson
open Finset Real
variable {ι : Type} [DecidableEq ι] {q p : ℝ}

def sampleRate (p : ℝ) := min (1/4) (1/multiplierConstant) * (p-1)^2

theorem sample_bounds (hp : 1 < p) (hu : p ≤ 2) :
    0 < sampleRate p ∧ sampleRate p ≤ 1/4 ∧
    multiplierConstant/(p-1)^2 * sampleRate p ≤ 1 := by
  have h := multiplierConstant_pos
  have he := sub_pos.mpr hp
  unfold sampleRate
  refine ⟨by positivity, (mul_le_of_le_one_right (by positivity) (pow_le_one₀ he.le
    (by linarith : p-1 ≤ 1))).trans (min_le_left _ _), ?_⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (min_le_right _ _) (sq_nonneg _)) (by positivity : 0 ≤ multiplierConstant/(p-1)^2)).trans_eq ?_
  field_simp

theorem split_nonneg (hq : 0 < q) (hu : q ≤ 1) (l : List ι)
    (f : Finset ι → Finset ι → ℝ) (hf : ∀ u s, 0 ≤ f u s) :
    0 ≤ splitAvg q l f := by
  induction l generalizing f with
  | nil => exact hf _ _
  | cons i l ih =>
    simp only [splitAvg]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (ih _ fun _ _ => hf _ _))
      (mul_nonneg hq.le (ih _ fun _ _ => hf _ _))

theorem absorbed_cost (hp : 1 < p) (hu : p ≤ 2) (l : List ι) (hn : l.Nodup)
    (h : Finset ι → ℝ) (hd : diminishing h) :
    2*splitAvg (sampleRate p) l (fun u _ => h u) +
      multiplierConstant/(p-1)^2 * splitAvg (sampleRate p) l (incrementSum h) ≤
    2*h l.toFinset := by
  obtain ⟨h₁,h₂,h₃⟩ := sample_bounds hp hu
  have hb := disjoint_average h₁ (by linarith) l hn h hd
  have hc := split_nonneg h₁ (by linarith) l (incrementSum h)
    (fun u s => sum_nonneg fun j _ => (hd j s s (Subset.refl _)).1)
  apply le_of_mul_le_mul_left _ h₁
  linarith only [hb,mul_le_mul_of_nonneg_right h₃ hc,
    mul_le_mul_of_nonneg_right h₂ hc]

#print axioms absorbed_cost
end Helson
