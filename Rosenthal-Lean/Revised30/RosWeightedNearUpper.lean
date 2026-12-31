import RosWeightedFrameSpec
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K]

theorem near_upper_at_cutoff (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (beta : ℝ) (hbeta : 0 < beta) (phaseOK : K → Prop)
    (hsampling : SamplingApproximation p.toReal beta phaseOK)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hframe : EuclideanFrame p.toReal K A C)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hδβ : δ/beta < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → ∀ k : Fin (n+1),
      ∃ N : ℕ, (N:ℝ) ≤ D*((n:ℝ)+costAt p w 1 k) ∧
        Fits p (K:=K) w (((2+δ/beta)/(1-δ/beta))^(1/p.toReal)) N ∧
        FitsY p (K:=K) w (((1+δ/beta)/(1-δ/beta))^(1/p.toReal)) N := by
  let r := p.toReal
  let A₀ := A^(1/(r-1))
  let C₁ := (2:ℝ)^(alpha r*(2*r/(r-1)))
  let C₂ := (2:ℝ)^(1/(r-1))/((2:ℝ)^(1/(r-1))-1)+2
  have hr : 0 < r-1 := by dsimp [r]; linarith
  have hA₀ : 0 ≤ A₀ := Real.rpow_nonneg hA _
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by
    have hh : 1 < (2:ℝ)^(1/(r-1)) := Real.one_lt_rpow (by norm_num) (by positivity)
    dsimp [C₂]
    exact add_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (sub_nonneg.mpr hh.le)) (by norm_num)
  obtain ⟨D₀,hD₀,h⟩ := uniform_listed_embedding_repeated p hp beta hbeta phaseOK hsampling δ hδ hδ1 hδβ (C+1) (by linarith)
  let D := 1+D₀*(1+A₀+C₁+C₂)^(r-1)
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro n hn w hw hw1 k
  let T := ∑ i : Fin n, if k.val ≤ i.val then w i^(2*r/(r-1)) else 0
  have hT : 0 ≤ T := by
    unfold T
    apply sum_nonneg
    intro i hi
    split
    · exact Real.rpow_nonneg (hw i) _
    · exact le_rfl
  have hf' : (n:ℝ)+costAt p w 1 k = (n:ℝ)+(k.val:ℝ)^(r/2)+T^(r-1) := by
    simp [costAt,r,T,add_assoc]
  obtain ⟨J₀,l₀,hl₀,hcost₀,G₀,hV₀,hP₀⟩ := head_lists_from_frame r hp A C hA hC hframe w hw k
  obtain ⟨J,l,hl,hcost,G,hV,hP⟩ := head_tail_lists r hp hn w hw hw1 k.val J₀ l₀ hl₀ G₀ hV₀ C hP₀
  let B := max 1 (A₀*(k.val:ℝ)^(r/2/(r-1))+C₁*T+C₂*(n:ℝ)^(1/(r-1)))
  have hB : 1 ≤ B := le_max_left _ _
  have hcost' : (∑ j, (l j:ℝ)^(1/(p.toReal-1))) ≤ B := by
    refine hcost.trans ?_
    apply le_trans _ (le_max_right _ _)
    change (∑ j, (l₀ j:ℝ)^(1/(r-1)))+C₁*T+(n:ℝ)^(1/(r-1))*C₂ ≤ _
    change _ ≤ A₀*(k.val:ℝ)^(r/2/(r-1)) at hcost₀
    linarith
  have hunit (x : Fin n → K) (hx : X p w x ≤ 1) : listMoment r (G x) ≤ C+1 := by
    apply (hP x).trans
    have h1 : RosComplex.lp p x ≤ 1 := (le_max_left _ _).trans hx
    have h2 : Real.sqrt (∑ i, (w i*‖x i‖)^2) ≤ 1 := (le_max_right _ _).trans hx
    have hs : 0 ≤ ∑ i, (w i*‖x i‖)^2 := sum_nonneg fun _ _ => sq_nonneg _
    have hs1 : (∑ i, (w i*‖x i‖)^2) ≤ 1 := by
      nlinarith [Real.sq_sqrt hs,Real.sqrt_nonneg (∑ i, (w i*‖x i‖)^2)]
    have hr0 : 0 < r := by dsimp [r]; linarith
    have h11 := Real.rpow_le_rpow (norm_nonneg _) h1 hr0.le
    change RosComplex.lp p x ^ p.toReal ≤ (1:ℝ)^p.toReal at h11
    rw [Real.one_rpow,lp_pow_general p hr0] at h11
    have h22 := Real.rpow_le_rpow hs hs1 (show 0 ≤ r/2 by positivity)
    rw [Real.one_rpow] at h22
    nlinarith [mul_le_mul_of_nonneg_left h22 hC]
  obtain ⟨M,hM,hMbound,hX,hY⟩ := h n w J l B hB hl hcost' G hV hunit
  have hBudget := upper_budget_root r A₀ C₁ C₂ (n:ℝ) (k.val:ℝ) T hp (by exact_mod_cast hn) (Nat.cast_nonneg _) hT hA₀ hC₁ hC₂
  have hMbound' := hMbound.trans (mul_le_mul_of_nonneg_left hBudget hD₀.le)
  refine ⟨n+M,?_,hX,hY⟩
  rw [Nat.cast_add,hf']
  have hsum : 0 ≤ (k.val:ℝ)^(r/2)+T^(r-1) := by positivity
  dsimp [D]
  nlinarith

#print axioms near_upper_at_cutoff
end
end RosWeighted
