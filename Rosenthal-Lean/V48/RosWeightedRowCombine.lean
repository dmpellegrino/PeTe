import RosWeightedTailSplit
import RosWeightedRowLarge
open Finset
namespace RosWeighted
noncomputable section
variable {I X : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Nonempty X]

def pointEnvelope (gamma : ℝ) (N : ℕ) (w : I → X → ℂ) (ω : PhaseSpace I X) (s : X) : ℝ :=
  2*(∑ a ∈ range (N+1), (2:ℝ)^a*
    (if ((2:ℝ)^a)^(-gamma) ≤ rankValue (fun i => ‖w i (ω.1 i s)‖) (2^a)
      then rankValue (fun i => ‖w i (ω.1 i s)‖) (2^a) else 0))

def largePrefixConstant (gamma : ℝ) : ℝ := 2/(1-(2:ℝ)^(-(1-gamma)))

theorem pointEnvelope_nonneg (gamma : ℝ) (N : ℕ) (w : I → X → ℂ) (ω : PhaseSpace I X) (s : X) :
    0 ≤ pointEnvelope gamma N w ω s := by
  unfold pointEnvelope
  apply mul_nonneg (by norm_num)
  apply sum_nonneg
  intro a ha
  apply mul_nonneg (by positivity)
  split
  · exact rankValue_nonneg _ _
  · exact le_rfl

theorem large_prefix (gamma : ℝ) (hg : gamma < 1) (m N : ℕ) :
    2*(∑ a ∈ (range (N+1)).filter (fun a => a < m), ((2:ℝ)^a)^(1-gamma)) ≤
      largePrefixConstant gamma*((2:ℝ)^m)^(1-gamma) := by
  have hsubset : (range (N+1)).filter (fun a => a < m) ⊆ range (m+1) := by
    intro a ha
    exact mem_range.mpr (by have := (mem_filter.mp ha).2; omega)
  have hh := sum_le_sum_of_subset_of_nonneg hsubset
    (fun a _ _ => Real.rpow_nonneg (by positivity : (0:ℝ)≤(2:ℝ)^a) (1-gamma))
  have h := hh.trans (dyadic_positive_prefix (1-gamma) (by linarith) m)
  unfold largePrefixConstant
  simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)

theorem clipped_row_compare (gamma : ℝ) (hg : 0 ≤ gamma) (hg1 : gamma < 1)
    (m N : ℕ) (hN : Fintype.card I ≤ 2^N)
    (w : I → X → ℂ) (ω : PhaseSpace I X) (s : X) :
    ‖phaseRow w ω s‖ ≤ pointEnvelope gamma N w ω s +
        largePrefixConstant gamma*((2:ℝ)^m)^(1-gamma) +
          ‖phaseRow (fun i x => clipped (((2:ℝ)^m)^(-gamma)) (w i x)) ω s‖ := by
  classical
  let B := ((2:ℝ)^m)^(-gamma)
  let v := fun i => ‖w i (ω.1 i s)‖
  have hlarge := row_large_dyadic v (fun _ => norm_nonneg _) gamma hg m N hN
  change (∑ i ∈ univ.filter (fun i => B < v i), v i) ≤
    pointEnvelope gamma N w ω s +
      2*(∑ a ∈ (range (N+1)).filter (fun a => a < m), ((2:ℝ)^a)^(1-gamma)) at hlarge
  have hdiff : ‖phaseRow w ω s - phaseRow (fun i x => clipped B (w i x)) ω s‖ ≤
      ∑ i ∈ univ.filter (fun i => B < v i), v i := by
    unfold phaseRow
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans_eq ?_
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    rw [← mul_sub,norm_mul,phaseScalar_norm,one_mul]
    by_cases h : ‖w i (ω.1 i s)‖ ≤ B
    · simp [clipped,h,v,not_lt.mpr h]
    · simp [clipped,h,v,lt_of_not_ge h]
  have htri := norm_sub_le
    (phaseRow w ω s-phaseRow (fun i x => clipped B (w i x)) ω s)
      (-phaseRow (fun i x => clipped B (w i x)) ω s)
  simp only [sub_neg_eq_add,sub_add_cancel,norm_neg] at htri
  have hpre := large_prefix gamma hg1 m N
  linarith

theorem combined_exceptional_count (gamma p A : ℝ) (hg : 0 ≤ gamma) (hg1 : gamma < 1)
    (m N : ℕ) (hN : Fintype.card I ≤ 2^N)
    (w : I → X → ℂ) (ω : PhaseSpace I X)
    (hsmall : (((univ.filter fun s : X => (2*A+5)*((2:ℝ)^m)^(1-gamma) <
      ‖phaseRow (fun i x => clipped (((2:ℝ)^m)^(-gamma)) (w i x)) ω s‖).card:ℝ) /
      Fintype.card X) ≤ ((2:ℝ)^m)^(1-p))
    (hD : 0 ≤ largePrefixConstant gamma+2*A+5) :
    (((univ.filter fun s : X => (largePrefixConstant gamma+2*A+5)*((2:ℝ)^m)^(1-gamma) <
      max (‖phaseRow w ω s‖-pointEnvelope gamma N w ω s) 0).card:ℝ) /
      Fintype.card X) ≤ ((2:ℝ)^m)^(1-p) := by
  classical
  have hs : (univ.filter fun s : X => (largePrefixConstant gamma+2*A+5)*((2:ℝ)^m)^(1-gamma) <
      max (‖phaseRow w ω s‖-pointEnvelope gamma N w ω s) 0) ⊆
      (univ.filter fun s : X => (2*A+5)*((2:ℝ)^m)^(1-gamma) <
        ‖phaseRow (fun i x => clipped (((2:ℝ)^m)^(-gamma)) (w i x)) ω s‖) := by
    intro s hs
    have hh := (mem_filter.mp hs).2
    have hnon : 0 ≤ (largePrefixConstant gamma+2*A+5)*((2:ℝ)^m)^(1-gamma) :=
      mul_nonneg hD (by positivity)
    have h := (lt_max_iff.mp hh).resolve_right (not_lt.mpr hnon)
    have hc := clipped_row_compare gamma hg hg1 m N hN w ω s
    apply mem_filter.mpr
    exact ⟨mem_univ _,by linarith⟩
  exact (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hs) (Nat.cast_nonneg _)).trans hsmall

#print axioms clipped_row_compare
#print axioms combined_exceptional_count
end
end RosWeighted
