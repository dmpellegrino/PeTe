import RosWeightedLogGapCost
import Mathlib.Data.Complex.Basic

open scoped ENNReal BigOperators
open Finset
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Definitionally identical to the checkpoint minimum; isolated to certify
    the transfer before its longer dependency chain has rebuilt. -/
def logGapMinDimension (P : ℕ → Prop) : WithTop ℕ := by
  classical
  exact if ∃ N, P N then ((sInf {N : ℕ | P N} : ℕ) : WithTop ℕ) else ⊤
def LogGapMinBound (P : ℕ → Prop) (a b : ℝ) : Prop :=
    ∃ N : ℕ, logGapMinDimension P = (N : WithTop ℕ) ∧ P N ∧ a ≤ (N:ℝ) ∧ (N:ℝ) ≤ b
theorem RosenthalRevised29Corollary61_from_TheoremA (hp : 2 < p.toReal)
    (hAmin :
    ∃ c : ℝ, 0 < c ∧ ∀ eps : ℝ, 0 < eps →
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ), 0 < n → ∀ (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → Antitone w →
      (∀ d : ℝ, (2:ℝ)^(1/p.toReal)+eps ≤ d →
        LogGapMinBound (fun N => Fits p (K:=ℝ) w d N) (c*F p w d) (B*F p w d) ∧
        LogGapMinBound (fun N => Fits p (K:=ℂ) w d N) (c*F p w d) (B*F p w d))) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ n : ℕ, 0 < n →
      LogGapMinBound (fun N => Fits p (K:=ℝ) (logGapWeights p n) 2 N)
        (c*RosLogGap.target p.toReal n) (B*RosLogGap.target p.toReal n) ∧
      LogGapMinBound (fun N => Fits p (K:=ℂ) (logGapWeights p n) 2 N)
        (c*RosLogGap.target p.toReal n) (B*RosLogGap.target p.toReal n) ∧
      ∀ i : ℕ, i < n →
        (∃ N : ℕ, logGapMinDimension (fun M => Fits p (K:=ℝ) (fun _ : Fin (i+1) => RosLogGap.weights p.toReal n i) 2 M)
           = (N : WithTop ℕ) ∧ (N:ℝ) ≤ B*n) ∧
        (∃ N : ℕ, logGapMinDimension (fun M => Fits p (K:=ℂ) (fun _ : Fin (i+1) => RosLogGap.weights p.toReal n i) 2 M)
           = (N : WithTop ℕ) ∧ (N:ℝ) ≤ B*n) := by
  have hlt : (2:ℝ)^(1/p.toReal) < 2 := by
    conv_rhs => rw [← Real.rpow_one (2:ℝ)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    exact (div_lt_one (by linarith : 0 < p.toReal)).2 (by linarith)
  let eps := 2-(2:ℝ)^(1/p.toReal)
  have heps : 0 < eps := by unfold eps; linarith
  have hd : (2:ℝ)^(1/p.toReal)+eps ≤ 2 := by unfold eps; linarith
  obtain ⟨C,hC,hF⟩ := logGap_F p hp
  obtain ⟨a,ha,hA⟩ := hAmin
  obtain ⟨b,hb,hB⟩ := hA eps heps
  refine ⟨a/C,2*b,div_pos ha hC,by positivity,?_⟩
  intro n hn
  obtain ⟨hlo,hup⟩ := hF n hn
  have h1 : a/C * RosLogGap.target p.toReal n ≤ a*F p (logGapWeights p n) 2 := by
    have h := (div_le_iff₀ hC).2 (by simpa [mul_comm] using hlo)
    calc
      _ = a*(RosLogGap.target p.toReal n/C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h ha.le
  have h2 : b*F p (logGapWeights p n) 2 ≤ (2*b)*RosLogGap.target p.toReal n := by
    linarith [mul_le_mul_of_nonneg_left hup hb.le]
  obtain ⟨hR,hQ⟩ := (hB n hn (logGapWeights p n) (logGapWeights_nonneg p) (logGapWeights_le_one p)
    (logGapWeights_antitone p hp n)) 2 hd
  have strengthen (P : ℕ → Prop) (h : LogGapMinBound P (a*F p (logGapWeights p n) 2) (b*F p (logGapWeights p n) 2)) :
      LogGapMinBound P (a/C*RosLogGap.target p.toReal n) ((2*b)*RosLogGap.target p.toReal n) := by
    obtain ⟨N,hN,hP,hl,hu⟩ := h
    exact ⟨N,hN,hP,h1.trans hl,hu.trans h2⟩
  refine ⟨strengthen _ hR,strengthen _ hQ,?_⟩
  intro i hi
  let w : Fin (i+1) → ℝ := fun _ => RosLogGap.weights p.toReal n i
  obtain ⟨hr,hq⟩ := (hB (i+1) (Nat.zero_lt_succ i) w
    (fun _ => RosLogGap.weight_nonneg ..) (fun _ => RosLogGap.weight_le_one ..)
    (fun _ _ _ => le_rfl)) 2 hd
  have hu : b*F p w 2 ≤ (2*b)*n := by
    have h := mul_le_mul_of_nonneg_left (logGap_prefix_F p hp n i hi) hb.le
    change b*F p w 2 ≤ _ at h
    linarith
  obtain ⟨N,hN,_,_,hNb⟩ := hr
  obtain ⟨M,hM,_,_,hMb⟩ := hq
  exact ⟨⟨N,hN,hNb.trans hu⟩,⟨M,hM,hMb.trans hu⟩⟩

#print axioms logGap_F
#print axioms logGap_prefix_F
#print axioms RosenthalRevised29Corollary61_from_TheoremA

end
end RosWeighted
