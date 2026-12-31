import RosWeightedZeroPadding
open Finset
namespace RosWeighted
noncomputable section
variable {M J : ℕ} {l : Fin J → ℕ}

def rankEnvelope (p γ : ℝ) (q : (j : Fin J) → Fin M → Fin (l j))
    (g : (j : Fin J) → Fin (l j) → ℝ) (a : ℕ) (s : Fin M) : ℝ :=
  (rankValue (fun j => truncPower p (((2:ℝ)^a)^(-γ)) g j (q j s)) (2^a))^(1/p)

def enlargedIncidenceConstant (p C : ℝ) (k0 : ℕ) : ℝ := max C ((2*(k0:ℝ))^(p+1))

/-- The same individual rank bound holds for all even dyadic ranks,
by enlarging its constant to absorb the finitely many small ranks. -/
theorem all_dyadic_rank_moments (p γ C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (hM : 0 < M) (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M)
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
    (a : ℕ) :
    finiteLp p (rankEnvelope p γ q g (a+1)) ≤
      (enlargedIncidenceConstant p C k0*
        (powerMoment p g/((2:ℝ)^(a+1))^(p+1) +
          (∑ j, if j.val < 2^a then 0 else ∑ x, (g j x)^p)/(M*((2:ℝ)^(a+1)))))^(1/p) := by
  let k : ℕ := 2^a
  let r : ℝ := 2*(k:ℝ)
  let D := enlargedIncidenceConstant p C k0
  have hk : 0 < k := by dsimp [k]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hrEq : ((2:ℝ)^(a+1)) = r := by dsimp [r,k]; push_cast; rw [pow_succ]; ring
  have hnat : 2^(a+1) = 2*k := by dsimp [k]; rw [pow_succ,mul_comm]
  have hD : 0 ≤ D := hC.trans (le_max_left _ _)
  have hP : 0 ≤ powerMoment p g := by
    unfold powerMoment
    exact sum_nonneg fun j _ => div_nonneg (sum_nonneg fun x _ => Real.rpow_nonneg (hg j x) _) (Nat.cast_nonneg _)
  have htail : 0 ≤ ∑ j, if j.val < k then 0 else ∑ x, (g j x)^p := by
    apply sum_nonneg
    intro j hj
    split
    · exact le_rfl
    · exact sum_nonneg fun x _ => Real.rpow_nonneg (hg j x) _
  have hS : 0 ≤ powerMoment p g/r^(p+1) +
      (∑ j, if j.val < k then 0 else ∑ x, (g j x)^p)/(M*r) :=
    add_nonneg (div_nonneg hP (Real.rpow_nonneg hr.le _)) (div_nonneg htail (by positivity))
  unfold rankEnvelope
  rw [hrEq,hnat,finiteLp_root p (by linarith) _ (fun _ => rankValue_nonneg _ _),
    Fintype.card_fin]
  change _ ≤ (D*(powerMoment p g/r^(p+1) +
      (∑ j, if j.val < k then 0 else ∑ x, (g j x)^p)/(M*r)))^(1/p)
  apply Real.rpow_le_rpow (div_nonneg (sum_nonneg fun s _ => rankValue_nonneg _ _) (Nat.cast_nonneg _)) _
    (by positivity)
  by_cases hkk : k0 ≤ k
  · have hh := normalized_large_rank p γ C hC hM q g hg k hk hV (hinc k hkk)
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS)
  · have hh := small_rank_moment p (r^(-γ)) hM hl hd q hq g hg (2*k)
    refine hh.trans ?_
    have hR : r^(p+1) ≤ D := (Real.rpow_le_rpow hr.le
      (by
        dsimp [r]
        have hk' : (k:ℝ) ≤ k0 := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hkk))
        linarith)
      (by linarith)).trans (le_max_right _ _)
    have hRp : 0 < r^(p+1) := Real.rpow_pos_of_pos hr _
    calc
      powerMoment p g = r^(p+1)*(powerMoment p g/r^(p+1)) := by field_simp
      _ ≤ D*(powerMoment p g/r^(p+1)) := mul_le_mul_of_nonneg_right hR (div_nonneg hP hRp.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg htail (by positivity))) hD

#print axioms all_dyadic_rank_moments
end
end RosWeighted
