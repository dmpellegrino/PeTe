import RosLogGapAux
import RosWeightedTarget

open scoped ENNReal BigOperators
open Finset
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
def logGapWeights (n : ℕ) : Fin n → ℝ :=
  fun i => RosLogGap.weights p.toReal n i.val

theorem logGapWeights_nonneg {n : ℕ} (i : Fin n) :
    0 ≤ logGapWeights p n i := RosLogGap.weight_nonneg ..

theorem logGapWeights_le_one {n : ℕ} (i : Fin n) :
    logGapWeights p n i ≤ 1 := RosLogGap.weight_le_one ..

theorem logGapWeights_antitone (hp : 2 < p.toReal) (n : ℕ) :
    Antitone (logGapWeights p n) := by
  intro i j hij
  exact RosLogGap.weight_antitone hp n hij

theorem logGap_costAt (hp : 2 < p.toReal) (n : ℕ) (k : Fin (n+1)) :
    (n:ℝ) + costAt p (logGapWeights p n) 2 k =
      RosLogGap.cutoffCost p.toReal n k.val := by
  unfold costAt RosLogGap.cutoffCost logGapWeights
  have hs : (∑ i : Fin n, if k.val ≤ i.val then
      RosLogGap.weights p.toReal n i.val ^ (2*p.toReal/(p.toReal-1)) else 0) =
      ∑ j ∈ Ico k.val n, RosLogGap.mass p.toReal n j := by
    simp only [RosLogGap.weights_mass hp]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if k.val ≤ j then RosLogGap.mass p.toReal n j else 0) n,
      ← sum_filter]
    congr 1
    ext j
    simp [and_comm]
  rw [hs]
  ring

theorem logGap_F_le_cutoff {n : ℕ} (w : Fin n → ℝ) (d : ℝ) (k : Fin (n+1)) :
    F p w d ≤ (n:ℝ)+costAt p w d k := by
  unfold F
  have hb : BddBelow (Set.range (costAt p w d)) := Set.toFinite (Set.range (costAt p w d)) |>.bddBelow
  exact add_le_add_left (csInf_le hb (Set.mem_range_self k)) _

theorem logGap_F (hp : 2 < p.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      RosLogGap.target p.toReal n ≤ C*F p (logGapWeights p n) 2 ∧
      F p (logGapWeights p n) 2 ≤ 2*RosLogGap.target p.toReal n := by
  obtain ⟨C,hC,hlo⟩ := RosLogGap.lower_cost hp
  refine ⟨C,hC,?_⟩
  intro n hn
  constructor
  · have h : RosLogGap.target p.toReal n / C - n ≤
        sInf (Set.range (costAt p (logGapWeights p n) 2)) := by
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨k,rfl⟩
      have h1 := hlo n hn k.val (Nat.le_of_lt_succ k.isLt)
      rw [← logGap_costAt p hp n k] at h1
      apply sub_le_iff_le_add.2
      rw [add_comm]
      exact (div_le_iff₀ hC).2 (by simpa [mul_comm] using h1)
    have hh := (sub_le_iff_le_add.mp h)
    rw [mul_comm C]
    apply (div_le_iff₀ hC).mp
    unfold F
    linarith
  · let k : Fin (n+1) := ⟨0,Nat.zero_lt_succ _⟩
    have h := logGap_F_le_cutoff p (logGapWeights p n) 2 k
    rw [logGap_costAt p hp n k] at h
    exact h.trans (RosLogGap.upper_cost hp n hn)

theorem logGap_prefix_F (hp : 2 < p.toReal) (n i : ℕ) (hi : i < n) :
    F p (fun _ : Fin (i+1) => RosLogGap.weights p.toReal n i) 2 ≤ 2*n := by
  let k : Fin (i+2) := ⟨0,Nat.zero_lt_succ _⟩
  let w := RosLogGap.weights p.toReal n i
  have hw := RosLogGap.weight_nonneg p.toReal n i
  have hs := logGap_F_le_cutoff p (fun _ : Fin (i+1) => w) 2 k
  unfold costAt at hs
  simp only [k, Nat.cast_zero, zero_le, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.zero_rpow (show p.toReal/2 ≠ 0 by linarith), zero_div, zero_add] at hs
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hw _), ← Real.rpow_mul hw,
    show 2*p.toReal/(p.toReal-1)*(p.toReal-1)=2*p.toReal by field_simp [show p.toReal-1 ≠ 0 by linarith]] at hs
  have hh := RosLogGap.symmetric_prefix hp n i
  have hu : (((i+1:ℕ):ℝ)^(p.toReal-1)*w^(2*p.toReal)/(2:ℝ)^(2*p.toReal)) ≤ n := by
    apply (div_le_self (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hw _))
      (Real.one_le_rpow (by norm_num) (by linarith))).trans
    simpa [Nat.cast_succ,mul_comm,w] using hh
  have hn : ((i+1:ℕ):ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hi)
  linarith

#print axioms logGap_F
#print axioms logGap_prefix_F
end
end RosWeighted
