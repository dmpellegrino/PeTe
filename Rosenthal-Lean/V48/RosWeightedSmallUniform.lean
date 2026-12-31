import RosWeightedSmallRisk
open Finset
namespace RosWeighted
noncomputable section
variable {I X : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Nonempty X]

def smallCut (M R : ℕ) (p : ℝ) : ℕ := ⌈(M:ℝ)*(R:ℝ)^(1-p)⌉₊

def smallRisk (C : Finset (I → X → ℂ)) (R : ℕ) (p A gamma : ℝ) :
    Finset (PhaseSpace I X) :=
  C.biUnion fun v => smallManyRows v (A*(R:ℝ)^(1-gamma)) (smallCut (Fintype.card X) R p)

theorem smallRisk_bound (C : Finset (I → X → ℂ)) (R : ℕ) (hR : 0 < R)
    (p A gamma K : ℝ) (hp : 2 < p) (hg : 2*gamma ≤ 1) (hK : 0 ≤ K)
    (hA : K+p+9 ≤ A)
    (hcount : (C.card:ℝ) ≤ Real.exp (K*Fintype.card X*(R:ℝ)^(2-p)))
    (hC : ∀ v ∈ C, admissibleSmall ((R:ℝ)^gamma) v) :
    RosUnion.mass (smallRisk C R p A gamma) ≤
      Real.exp (-4*(smallCut (Fintype.card X) R p:ℝ)*R) := by
  classical
  let M := Fintype.card X
  let h := smallCut M R p
  have hM : 0 < M := Fintype.card_pos
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : (0:ℝ) < R := by positivity
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨hh,_,hbudget,hrow⟩ := critical_row_count M hM R p hR' hp
  have hbound : ∀ v ∈ C, RosUnion.mass (smallManyRows v (A*(R:ℝ)^(1-gamma)) h) ≤
      (Nat.choose M h:ℝ)*(4:ℝ)^h*Real.exp (-(A*h*R)+h*(R:ℝ)^(2*gamma)) := by
    intro v hv
    have ha := hC v hv
    have hm := smallManyRows_mass v ((R:ℝ)^gamma) (A*(R:ℝ)^(1-gamma))
      (Real.rpow_nonneg hr0.le _) (by positivity) ha.1 ha.2 h
    have he : (R:ℝ)^gamma*(A*(R:ℝ)^(1-gamma)) = A*R := by
      rw [← mul_assoc,mul_comm ((R:ℝ)^gamma) A,mul_assoc,← Real.rpow_add hr0,
        show gamma+(1-gamma)=1 by ring,Real.rpow_one]
    have he2 : ((R:ℝ)^gamma)^2 = (R:ℝ)^(2*gamma) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      congr 1
      norm_num [mul_comm]
    rw [he,he2] at hm
    have ee : (h:ℝ)*(R:ℝ)^(2*gamma)-h*(A*R) = -(A*h*R)+h*(R:ℝ)^(2*gamma) := by ring
    rw [ee] at hm
    exact hm
  unfold smallRisk
  change RosUnion.mass (C.biUnion fun v => smallManyRows v (A*(R:ℝ)^(1-gamma)) h) ≤ _
  calc
    _ ≤ (C.card:ℝ)*((Nat.choose M h:ℝ)*(4:ℝ)^h*Real.exp (-(A*h*R)+h*(R:ℝ)^(2*gamma))) :=
      RosUnion.union_bound C _ _ hbound
    _ ≤ Real.exp (K*M*(R:ℝ)^(2-p))*((Nat.choose M h:ℝ)*(4:ℝ)^h*Real.exp (-(A*h*R)+h*(R:ℝ)^(2*gamma))) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc]
      simpa only [neg_mul] using small_union_strong_decay M h hM hh R p K A hR' hp hK hA hbudget hrow gamma hg

theorem smallRisk_simultaneous_mass (N : ℕ) (C : ℕ → Finset (I → X → ℂ))
    (p A gamma K : ℝ) (hp : 2 < p) (hg : 2*gamma ≤ 1) (hK : 0 ≤ K)
    (hA : K+p+9 ≤ A)
    (hcount : ∀ k ∈ range N, ((C k).card:ℝ) ≤
      Real.exp (K*Fintype.card X*((2:ℝ)^k)^(2-p)))
    (hC : ∀ k ∈ range N, ∀ v ∈ C k, admissibleSmall (((2:ℝ)^k)^gamma) v) :
    RosUnion.mass ((range N).biUnion fun k => smallRisk (C k) (2^k) p A gamma) ≤ 1/15 := by
  classical
  let h := fun k => smallCut (Fintype.card X) (2^k) p
  have hh (k : ℕ) : 0 < h k := by
    have hc := critical_row_count (Fintype.card X) Fintype.card_pos ((2:ℕ)^k) p
      (by exact_mod_cast Nat.one_le_pow k 2 (by decide)) hp
    simpa [h,smallCut] using hc.1
  have hbound (k : ℕ) (hk : k ∈ range N) :
      RosUnion.mass (smallRisk (C k) (2^k) p A gamma) ≤
        Real.exp (-4*(h k:ℝ)*(2:ℝ)^k) := by
    have hc := smallRisk_bound (C k) (2^k) (by positivity) p A gamma K hp hg hK hA
      (by exact_mod_cast hcount k hk) (by simpa using hC k hk)
    simpa [h] using hc
  have hs : ((range N).biUnion fun k => smallRisk (C k) (2^k) p A gamma).card ≤
    ∑ k ∈ range N, (smallRisk (C k) (2^k) p A gamma).card := card_biUnion_le
  unfold RosUnion.mass at *
  have hs' : (((range N).biUnion fun k => smallRisk (C k) (2^k) p A gamma).card:ℝ) ≤ ((∑ k ∈ range N, (smallRisk (C k) (2^k) p A gamma).card:ℕ):ℝ) := by exact_mod_cast hs
  refine (div_le_div_of_nonneg_right hs' (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_sum,sum_div]
  exact (sum_le_sum hbound).trans (small_risk_sum N h hh)

#print axioms smallRisk_bound
#print axioms smallRisk_simultaneous_mass
end
end RosWeighted
