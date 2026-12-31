import RosWeightedCost
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finite
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {n N : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Given a normalized embedding and a positive master constant, the cutoff
bound implies the exact dimension-dependent lower estimate for F. -/
theorem cost_bound (hp : 2 < p.toReal) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : Antitone w) {D C : ℝ} (hD : 1 ≤ D) (hC : 0 < C)
    (hn : 0 < n) (hnN : n ≤ N)
    (hmaster : ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) →
      ∀ H : ℝ, 0 ≤ H → (∀ i, w i^2*z i ≤ H) →
      ∑ i, w i^2*z i ≤ C*D^2*((N:ℝ)^(1/p.toReal)*(∑ i, z i^p.toReal)^(1/p.toReal)
        +(N:ℝ)^(2/p.toReal)*H)) :
    F p w D ≤ (1+(2*C+1)^(p.toReal/2)+(2*C)^p.toReal)*(N:ℝ) := by
  let R := 2*C*D^2*(N:ℝ)^(2/p.toReal)
  let k : Fin (n+1) := ⟨min n ⌈R⌉₊, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hp0 : 0 < p.toReal := by linarith
  have hp1 : 0 < p.toReal-1 := by linarith
  have hD0 : 0 < D := by linarith
  have hR : 0 ≤ R := by unfold R; positivity
  have hNk : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hk : (k.val:ℝ) ≤ R+1 := by
    apply le_trans _ (Nat.ceil_lt_add_one hR).le
    exact_mod_cast (min_le_right n ⌈R⌉₊)
  have hhead := head_cost hp hC.le hD hNk (Nat.cast_nonneg k.val) hk
  have hbdd : BddBelow (Set.range (costAt p w D)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j,rfl⟩
    unfold costAt
    have hs : 0 ≤ ∑ i : Fin n, if j.val ≤ i.val then w i^(2*p.toReal/(p.toReal-1)) else 0 := by
      apply sum_nonneg
      intro i _
      split
      · exact Real.rpow_nonneg (hw i) _
      · exact le_rfl
    exact add_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hD0.le _))
      (div_nonneg (Real.rpow_nonneg hs _) (Real.rpow_nonneg hD0.le _))
  have hcost : costAt p w D k ≤ ((2*C+1)^(p.toReal/2)+(2*C)^p.toReal)*(N:ℝ) := by
    by_cases hk' : n ≤ ⌈R⌉₊
    · have hkval : k.val = n := min_eq_left hk'
      unfold costAt
      have hzero : (∑ i : Fin n, if k.val ≤ i.val then w i^(2*p.toReal/(p.toReal-1)) else 0) = 0 := by
        apply sum_eq_zero
        intro i _
        rw [hkval, if_neg (not_le_of_gt i.isLt)]
      rw [hzero, Real.zero_rpow hp1.ne', zero_div, add_zero]
      apply hhead.trans
      rw [add_mul]
      exact le_add_of_nonneg_right (by positivity)
    · have hlt : ⌈R⌉₊ < n := lt_of_not_ge hk'
      let j : Fin n := ⟨⌈R⌉₊,hlt⟩
      have hkval : k.val = j.val := min_eq_right hlt.le
      have hRj : R ≤ (j.val:ℝ) := Nat.le_ceil R
      have ht := tail_cost p hp w hw hm hD0 hC j hRj hmaster
      unfold costAt
      rw [hkval]
      change (j.val:ℝ)^(p.toReal/2)/D^p.toReal +
        (tail p.toReal w j)^(p.toReal-1)/D^(2*p.toReal) ≤ _
      rw [hkval] at hhead
      rw [add_mul]
      exact add_le_add hhead ht
  have he := csInf_le hbdd (Set.mem_range_self k)
  unfold F
  have hnN' : (n:ℝ) ≤ N := by exact_mod_cast hnN
  calc
    _ ≤ (N:ℝ) + costAt p w D k := add_le_add hnN' he
    _ ≤ (N:ℝ)+((2*C+1)^(p.toReal/2)+(2*C)^p.toReal)*(N:ℝ) := add_le_add_left hcost _
    _ = _ := by ring

/-- Any weighted embedding is injective. -/
theorem fits_dimension {K : Type} [NormedField K] (w : Fin n → ℝ) (D : ℝ)
    (h : Fits p (K:=K) w D N) : n ≤ N := by
  obtain ⟨a,ha,T,hT⟩ := h
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    have hl := (hT x).1
    rw [hx, show RosComplex.lp p (0 : Fin N → K) = 0 from norm_zero] at hl
    have hlp : RosComplex.lp p x ≤ 0 :=
      (le_max_left _ _).trans (nonpos_of_mul_nonpos_right hl ha)
    have he : (WithLp.equiv p (Fin n → K)).symm x = 0 := norm_le_zero_iff.mp hlp
    exact congrArg (WithLp.equiv p (Fin n → K)) he
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  simpa using hh

/-- The lower bound for X in the revised theorem, for real scalars,
uniform in D ≥ 1 and all sorted weights. -/
theorem theoremA_lower_real (hp : 2 < p.toReal) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n N : ℕ) (w : Fin n → ℝ) (D : ℝ),
      0 < n → 1 ≤ D → (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → Antitone w →
        Fits p (K:=ℝ) w D N → F p w D ≤ K*(N:ℝ) := by
  obtain ⟨C,hC,hmaster⟩ := master p hp
  refine ⟨1+(2*C+1)^(p.toReal/2)+(2*C)^p.toReal, by positivity, ?_⟩
  intro n N w D hn hD hw hw' hm hf
  have hnN := fits_dimension p w D hf
  obtain ⟨a,ha,T,hT⟩ := hf
  have had : 0 < a*D := mul_pos ha (by linarith)
  let S := (a*D)⁻¹ • T
  have hscale (x : Fin n → ℝ) : RosComplex.lp p (S x) = (a*D)⁻¹ * RosComplex.lp p (T x) := by
    change ‖(WithLp.equiv p (Fin N → ℝ)).symm ((a*D)⁻¹ • T x)‖ = _
    change ‖(a*D)⁻¹ • (WithLp.equiv p (Fin N → ℝ)).symm (T x)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr had).le]
    rfl
  have hSl (x : Fin n → ℝ) : X p w x / D ≤ RosComplex.lp p (S x) := by
    rw [hscale, le_inv_mul_iff₀ had]
    have H := (hT x).1
    convert H using 1
    field_simp [show D ≠ 0 by linarith] <;> ring
  have hSu (x : Fin n → ℝ) : RosComplex.lp p (S x) ≤ X p w x := by
    rw [hscale, inv_mul_le_iff₀ had]
    exact (hT x).2
  exact cost_bound p hp w hw hm hD hC hn hnN
    (fun z hz H hH hzH => hmaster n N w z D H hw hw' hz (by linarith) hH hzH S hSl hSu)

#print axioms cost_bound
#print axioms fits_dimension
#print axioms theoremA_lower_real
end
end RosWeighted
