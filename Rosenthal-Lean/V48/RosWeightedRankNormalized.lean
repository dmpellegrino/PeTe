import RosWeightedMomentBound
import RosWeightedSamplingSpec
open Finset
namespace RosWeighted
noncomputable section
variable {M J : ℕ} {l : Fin J → ℕ}

/-- The exact normalized rank estimate with cutoff r^(-gamma). -/
theorem normalized_large_rank (p γ C : ℝ) (hC : 0 ≤ C) (hM : 0 < M)
    (q : (j : Fin J) → Fin M → Fin (l j))
    (g : (j : Fin J) → Fin (l j) → ℝ) (hg : ∀ j x, 0 ≤ g j x)
    (k : ℕ) (hk : 0 < k) (hV : powerMoment 2 g ≤ 1)
    (hinc : ∀ A : (j : Fin J) → Finset (Fin (l j)),
      targetDensity A ≤ (2*(k:ℝ))^(2*γ) →
      ((univ.filter fun s : Fin M => 2*k ≤
        (univ.filter fun j => q j s ∈ A j).card).card : ℝ) ≤
        C*((M:ℝ)*targetDensity A/(2*(k:ℝ))^(p+1) +
          (targetSize (tailTarget k A):ℝ)/(2*(k:ℝ)))) :
    (∑ s : Fin M, rankValue (fun j => truncPower p ((2*(k:ℝ))^(-γ)) g j (q j s)) (2*k))/(M:ℝ) ≤
      C*(powerMoment p g/(2*(k:ℝ))^(p+1) +
        (∑ j, if j.val < k then 0 else (∑ x, (g j x)^p))/(M*(2*(k:ℝ)))) := by
  let r : ℝ := 2*(k:ℝ)
  let a := r^(-γ)
  have hr : 0 < r := by dsimp [r]; positivity
  have ha : 0 < a := Real.rpow_pos_of_pos hr _
  have ha2 : a^2 = r^(-(2*γ)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hr.le]
    congr 1
    ring
  have hV' : powerMoment 2 g/a^2 ≤ r^(2*γ) := by
    calc
      _ ≤ 1/a^2 := div_le_div_of_nonneg_right hV (by positivity)
      _ = _ := by rw [ha2,Real.rpow_neg hr.le,one_div,inv_inv]
  have hV'' : powerMoment 2 g/a^2 ≤ r^(1-(1-2*γ)) := by
    rw [show 1-(1-2*γ)=2*γ by ring]
    exact hV'
  have hi : ∀ A : (j : Fin J) → Finset (Fin (l j)),
      targetDensity A ≤ r^(1-(1-2*γ)) →
      ((univ.filter fun s : Fin M => 2*k ≤
        (univ.filter fun j => q j s ∈ A j).card).card : ℝ) ≤
        C*((M:ℝ)*targetDensity A/r^(p+1) +
          (targetSize (tailTarget k A):ℝ)/r) := by
    rw [show 1-(1-2*γ)=2*γ by ring]
    exact hinc
  have h := large_rank_moment p a (1-2*γ) C ha hC q g hg k hk hV'' hi
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg M)).trans_eq ?_
  change C*((M:ℝ)*powerMoment p g/r^(p+1) +
          (∑ j, if j.val < k then 0 else ∑ x, (g j x)^p)/r)/(M:ℝ) = _
  have hM' : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  dsimp [r]
  field_simp
  <;> ring

/-- For the finitely many small ranks, the balanced fibers alone suffice. -/
theorem small_rank_moment (p a : ℝ) (hM : 0 < M) (hl : ∀ j, 0 < l j)
    (hd : ∀ j, l j ∣ M) (q : (j : Fin J) → Fin M → Fin (l j))
    (hq : ∀ j x, (univ.filter fun s => q j s = x).card = M/l j)
    (g : (j : Fin J) → Fin (l j) → ℝ) (hg : ∀ j x, 0 ≤ g j x) (r : ℕ) :
    (∑ s : Fin M, rankValue (fun j => truncPower p a g j (q j s)) r)/(M:ℝ) ≤ powerMoment p g := by
  let A : SamplingArray (M:=M) l ℝ := ⟨q,fun _ _ => 0,hq⟩
  have h1 : (∑ s : Fin M, rankValue (fun j => truncPower p a g j (q j s)) r) ≤
      ∑ s : Fin M, ∑ j, (g j (q j s))^p := by
    apply sum_le_sum
    intro s hs
    exact (rankValue_le_sum _ (fun j => truncPower_nonneg p a g hg j _) r).trans
      (sum_le_sum fun j _ => truncPower_le p a g hg j _)
  refine (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg M)).trans_eq ?_
  rw [sum_comm,Finset.sum_div,powerMoment]
  apply sum_congr rfl
  intro j hj
  have h := balanced_moment A hM hl hd j (g j) p
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hg _ _)] using h

#print axioms normalized_large_rank
#print axioms small_rank_moment
end
end RosWeighted
