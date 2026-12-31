import RosWeightedActualEnvelope
open Finset
namespace RosWeighted
noncomputable section
variable {M J : ℕ} {l : Fin J → ℕ}

theorem padded_moment_tail {N : ℕ} (hJ : J ≤ 2^N) (hM : 0 < M)
    (hl : ∀ j, 0 < l j) (p : ℝ) (g : (j : Fin J) → Fin (l j) → ℝ) (a : ℕ) :
    (∑ j ∈ Ico a (2^N), padZero (fun j => (l j:ℝ)/M) j *
      padZero (fun j => (∑ x, (g j x)^p)/(l j:ℝ)) j) =
        (∑ j, if j.val < a then 0 else ∑ x, (g j x)^p)/(M:ℝ) := by
  simp_rw [padZero_mul]
  rw [padZero_tail _ hJ,Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  by_cases hja : j.val < a
  · simp [hja]
  · simp [hja]
    field_simp [Nat.cast_ne_zero.mpr (hl j).ne',Nat.cast_ne_zero.mpr hM.ne'] <;> ring

/-- Complete Lp bound on E, the sum of all truncated dyadic ranks. -/
theorem RosenthalV48_large_envelope (p γ C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (hM : 0 < M) (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M) (hmono : Antitone l)
    (hbudget : ∑ j, ((l j:ℝ)/M)^(1/(p-1)) ≤ 1)
    (q : (j : Fin J) → Fin M → Fin (l j))
    (hq : ∀ j x, (univ.filter fun s => q j s = x).card = M/l j)
    (g : (j : Fin J) → Fin (l j) → ℝ) (hg : ∀ j x, 0 ≤ g j x)
    (hV : powerMoment 2 g ≤ 1) (k0 : ℕ)
    (hinc : ∀ k ≥ k0, ∀ A : (j : Fin J) → Finset (Fin (l j)),
      targetDensity A ≤ (2*(k:ℝ))^(2*γ) →
      ((univ.filter fun s : Fin M => 2*k ≤
        (univ.filter fun j => q j s ∈ A j).card).card : ℝ) ≤
        C*((M:ℝ)*targetDensity A/(2*(k:ℝ))^(p+1) +
          (targetSize (tailTarget k A):ℝ)/(2*(k:ℝ))))
    (N : ℕ) (hJ : J ≤ 2^N) :
    finiteLp p (fun s => rankEnvelope p γ q g 0 s +
       ∑ a ∈ range N, (2:ℝ)^(a+1)*rankEnvelope p γ q g (a+1) s) ≤
      largeSeriesConstant p (enlargedIncidenceConstant p C k0)*(powerMoment p g)^(1/p) := by
  let L := padZero (fun j : Fin J => (l j:ℝ)/M)
  let P := padZero (fun j : Fin J => (∑ x, (g j x)^p)/(l j:ℝ))
  let D := enlargedIncidenceConstant p C k0
  have hD : 0 ≤ D := hC.trans (le_max_left _ _)
  have hL0 : ∀ j : Fin J, (0:ℝ) ≤ (l j:ℝ)/M := by intro j; positivity
  have hP0 : ∀ j : Fin J, (0:ℝ) ≤ (∑ x, (g j x)^p)/(l j:ℝ) :=
    fun j => div_nonneg (sum_nonneg fun x _ => Real.rpow_nonneg (hg j x) _) (Nat.cast_nonneg _)
  have hL' : ∀ j, 0 ≤ L j := padZero_nonneg _ hL0
  have hP' : ∀ j, 0 ≤ P j := padZero_nonneg _ hP0
  have hLm : Antitone L := padZero_antitone _ hL0 (fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hmono hij)) (Nat.cast_nonneg _))
  have hsum : ∑ j ∈ range (2^N), P j = powerMoment p g := padZero_sum _ hJ
  have hb : ∑ j ∈ range (2^N), (L j)^(1/(p-1)) ≤ 1 := by
    dsimp [L]
    have ht : 1/(p-1) ≠ 0 := div_ne_zero one_ne_zero (by linarith)
    simp_rw [padZero_rpow _ _ ht]
    rwa [padZero_sum _ hJ]
  have hY : ∀ a s, 0 ≤ rankEnvelope p γ q g a s :=
    fun a s => Real.rpow_nonneg (rankValue_nonneg _ _) _
  have hY0 : finiteLp p (rankEnvelope p γ q g 0) ≤ (∑ j ∈ range (2^N), P j)^(1/p) := by
    rw [hsum]
    unfold rankEnvelope
    rw [finiteLp_root p (by linarith) _ (fun _ => rankValue_nonneg _ _),Fintype.card_fin]
    apply Real.rpow_le_rpow (div_nonneg (sum_nonneg fun s _ => rankValue_nonneg _ _) (Nat.cast_nonneg _)) _
      (by positivity)
    exact small_rank_moment p _ hM hl hd q hq g hg _
  have hYlarge : ∀ a ∈ range N, finiteLp p (rankEnvelope p γ q g (a+1)) ≤
      (D*((∑ j ∈ range (2^N), P j)/((2:ℝ)^(a+1))^(p+1) +
        (∑ j ∈ Ico (2^a) (2^N), L j*P j)/((2:ℝ)^(a+1))))^(1/p) := by
    intro a ha
    rw [hsum]
    have ht := padded_moment_tail hJ hM hl p g (2^a)
    change (∑ j ∈ Ico (2^a) (2^N), L j*P j) = _ at ht
    rw [ht,div_div]
    exact all_dyadic_rank_moments p γ C hp hC hM hl hd q hq g hg hV k0 hinc a
  have H := large_series_bound N p D (by linarith) hD L P hL' hP' hLm hb
    (rankEnvelope p γ q g) hY hY0 hYlarge
  rwa [hsum] at H

#print axioms RosenthalV48_large_envelope
end
end RosWeighted
