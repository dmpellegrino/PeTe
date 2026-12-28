import RosWeightedRankMap
open Finset
namespace RosWeighted
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def upperRank (v : I → ℝ) (i : I) : ℕ :=
  (univ.filter fun j => v i ≤ v j).card

def rankBin (v : I → ℝ) (i : I) : ℕ := Nat.log 2 (upperRank v i)

theorem upperRank_pos (v : I → ℝ) (i : I) : 0 < upperRank v i :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩

theorem rankBin_card (v : I → ℝ) (S : Finset I) (a : ℕ) :
    (S.filter fun i => rankBin v i = a).card ≤ 2^(a+1) := by
  classical
  let H := S.filter fun i => rankBin v i = a
  by_cases hH : H.Nonempty
  · let T := H.image v
    have hT : T.Nonempty := hH.image _
    obtain ⟨i,hi,he⟩ := mem_image.mp (min'_mem T hT)
    have hsub : H ⊆ univ.filter fun j => v i ≤ v j := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [he]
      exact min'_le T _ (mem_image.mpr ⟨j,hj,rfl⟩)
    have h := card_le_card hsub
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (upperRank v i)
    have ha := (mem_filter.mp hi).2
    change Nat.log 2 (upperRank v i) = a at ha
    rw [ha] at hlt
    exact h.trans hlt.le
  · change H.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hH]
    simp

theorem rankBin_value (v : I → ℝ) (i : I) (a : ℕ) (hi : rankBin v i = a) :
    v i ≤ rankValue v (2^a) := by
  have h := Nat.pow_log_le_self 2 (upperRank_pos v i).ne'
  change Nat.log 2 (upperRank v i) = a at hi
  rw [hi] at h
  exact rankValue_ge_of_hit v _ (by positivity) _ h

/-- Rowwise large-entry estimate, using dyadic bins of upper ranks.
A factor two is harmless and avoids choosing an ordering of tied values. -/
theorem row_large_dyadic (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    (γ : ℝ) (hγ : 0 ≤ γ) (m N : ℕ) (hN : Fintype.card I ≤ 2^N) :
    ∑ i ∈ univ.filter (fun i => ((2:ℝ)^m)^(-γ) < v i), v i ≤
      2*(∑ a ∈ range (N+1), (2:ℝ)^a*
        (if ((2:ℝ)^a)^(-γ) ≤ rankValue v (2^a) then rankValue v (2^a) else 0)) +
      2*(∑ a ∈ (range (N+1)).filter (fun a => a < m), ((2:ℝ)^a)^(1-γ)) := by
  classical
  let S := univ.filter fun i => ((2:ℝ)^m)^(-γ) < v i
  let Y := fun a : ℕ => if ((2:ℝ)^a)^(-γ) ≤ rankValue v (2^a) then rankValue v (2^a) else 0
  let W := fun a : ℕ => if a < m then ((2:ℝ)^a)^(-γ) else 0
  have hYW (a : ℕ) : 0 ≤ Y a + W a := by
    dsimp [Y,W]
    split <;> split <;> try positivity
    all_goals linarith [rankValue_nonneg v (2^a),Real.rpow_nonneg (by positivity : (0:ℝ)≤2^a) (-γ)]
  have hmap : ∀ i ∈ S, rankBin v i ∈ range (N+1) := by
    intro i hi
    apply mem_range.mpr
    have hc := (card_le_univ (univ.filter fun j : I => v i ≤ v j)).trans hN
    have h := Nat.log_mono_right (b:=2) hc
    rw [Nat.log_pow (by norm_num : 1<2)] at h
    exact Nat.lt_succ_of_le h
  rw [← sum_fiberwise_of_maps_to hmap v]
  change (∑ a ∈ range (N+1), ∑ i ∈ S.filter (fun i => rankBin v i = a), v i) ≤ _
  have hmain : ∑ a ∈ range (N+1), ∑ i ∈ S.filter (fun i => rankBin v i = a), v i ≤
      ∑ a ∈ range (N+1), 2*(2:ℝ)^a*(Y a+W a) := by
    apply sum_le_sum
    intro a ha
    have hc : ((S.filter fun i => rankBin v i = a).card:ℝ) ≤ 2*(2:ℝ)^a := by
      rw [mul_comm, ← pow_succ]
      exact_mod_cast rankBin_card v S a
    have hterm : ∀ i ∈ S.filter (fun i => rankBin v i = a), v i ≤ Y a+W a := by
      intro i hi
      have hvz := rankBin_value v i a (mem_filter.mp hi).2
      have hvs := (mem_filter.mp (mem_filter.mp hi).1).2
      by_cases hz : ((2:ℝ)^a)^(-γ) ≤ rankValue v (2^a)
      · have hw : 0 ≤ W a := by dsimp [W]; split <;> positivity
        simpa [Y,hz] using hvz.trans (le_add_of_nonneg_right (a:=rankValue v (2^a)) hw)
      · by_cases ham : a < m
        · simp [Y,W,hz,ham]
          exact hvz.trans (not_le.mp hz).le
        · have hpow : (2:ℝ)^m ≤ (2:ℝ)^a := pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_gt ham)
          have ht := Real.rpow_le_rpow_of_nonpos (by positivity : (0:ℝ)<(2:ℝ)^m) hpow (by linarith : -γ≤0)
          exact False.elim (hz (ht.trans (hvs.le.trans hvz)))
    calc
      _ ≤ ∑ i ∈ S.filter (fun i => rankBin v i = a), (Y a+W a) := sum_le_sum hterm
      _ = ((S.filter fun i => rankBin v i = a).card:ℝ)*(Y a+W a) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (hYW a)
  refine hmain.trans_eq ?_
  simp_rw [mul_assoc,mul_add,sum_add_distrib,← mul_sum]
  congr 2
  rw [sum_filter]
  apply sum_congr rfl
  intro a ha
  by_cases ham : a < m
  · simp [W,ham]
    rw [show (2:ℝ)^a*((2:ℝ)^a)^(-γ) = ((2:ℝ)^a)^(1-γ) by
      conv_lhs => lhs; rw [← Real.rpow_one ((2:ℝ)^a)]
      rw [← Real.rpow_add (by positivity)]
      congr 1 <;> ring]
  · simp [W,ham]

#print axioms row_large_dyadic
end
end RosWeighted
