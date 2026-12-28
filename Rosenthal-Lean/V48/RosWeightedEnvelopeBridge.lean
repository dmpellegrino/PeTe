import RosWeightedEventJoin
import RosWeightedEnvelopeBound
open Finset
namespace RosWeighted
noncomputable section
variable {M J : ℕ} {l : Fin J → ℕ}

theorem pointEnvelope_eq (p gamma : ℝ) (hp : 0 < p) (N : ℕ)
    (q : (j : Fin J) → Fin M → Fin (l j))
    (w : (j : Fin J) → Fin (l j) → ℂ) (ω : PhaseSpace (Fin J) (Fin M)) (s : Fin M) :
    pointEnvelope gamma N (fun i x => w i (q i x)) ω s =
      2*(rankEnvelope p gamma (fun j x => q j (ω.1 j x)) (fun j x => ‖w j x‖) 0 s +
        ∑ a ∈ range N, (2:ℝ)^(a+1)*rankEnvelope p gamma
          (fun j x => q j (ω.1 j x)) (fun j x => ‖w j x‖) (a+1) s) := by
  unfold pointEnvelope
  rw [sum_range_succ']
  simp_rw [rankEnvelope_eq p gamma hp _ _ (fun j x => norm_nonneg _)]
  simp only [pow_zero,one_mul]
  ring

theorem moment_finiteLp {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (p : ℝ) (hp : 0 < p) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    moment p f = (finiteLp p f)^p := by
  unfold moment finiteLp
  rw [← Real.rpow_mul (div_nonneg (sum_nonneg fun x _ => Real.rpow_nonneg (hf x) _) (Nat.cast_nonneg _)),
    show 1/p*p=1 by field_simp, Real.rpow_one]

theorem pointEnvelope_moment (p gamma C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (hM : 0 < M) (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M) (hmono : Antitone l)
    (hbudget : ∑ j, ((l j:ℝ)/M)^(1/(p-1)) ≤ 1)
    (q : (j : Fin J) → Fin M → Fin (l j))
    (hq : ∀ j x, (univ.filter fun s => q j s = x).card = M/l j)
    (w : (j : Fin J) → Fin (l j) → ℂ)
    (hV : powerMoment 2 (fun j x => ‖w j x‖) ≤ 1) (k0 : ℕ)
    (ω : PhaseSpace (Fin J) (Fin M))
    (hinc : ∀ k ≥ k0, ∀ A : (j : Fin J) → Finset (Fin (l j)),
      targetDensity A ≤ (2*(k:ℝ))^(2*gamma) →
      ((univ.filter fun s : Fin M => 2*k ≤
        (univ.filter fun j => q j (ω.1 j s) ∈ A j).card).card : ℝ) ≤
        C*((M:ℝ)*targetDensity A/(2*(k:ℝ))^(p+1) +
          (targetSize (tailTarget k A):ℝ)/(2*(k:ℝ))))
    (N : ℕ) (hJ : J ≤ 2^N) :
    letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    moment p (pointEnvelope gamma N (fun i x => w i (q i x)) ω) ≤
      (2*largeSeriesConstant p (enlargedIncidenceConstant p C k0))^p *
        powerMoment p (fun j x => ‖w j x‖) := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let q' := fun (j : Fin J) (s : Fin M) => q j (ω.1 j s)
  let g := fun (j : Fin J) (x : Fin (l j)) => ‖w j x‖
  have hq' : ∀ j x, (univ.filter fun s => q' j s = x).card = M/l j := by
    intro j x
    exact balanced_perm (q j) (hq j) (ω.1 j) x
  have he := RosenthalV48_large_envelope p gamma C hp hC hM hl hd hmono hbudget q' hq' g
    (fun j x => norm_nonneg _) hV k0 hinc N hJ
  let F := fun s => rankEnvelope p gamma q' g 0 s +
    ∑ a ∈ range N, (2:ℝ)^(a+1)*rankEnvelope p gamma q' g (a+1) s
  have hF : ∀ s, 0 ≤ F s := by
    intro s
    dsimp [F]
    exact add_nonneg (Real.rpow_nonneg (rankValue_nonneg _ _) _)
      (sum_nonneg fun a _ => mul_nonneg (by positivity) (Real.rpow_nonneg (rankValue_nonneg _ _) _))
  have hEq : pointEnvelope gamma N (fun i x => w i (q i x)) ω = fun s => 2*F s := by
    funext s
    exact pointEnvelope_eq p gamma (by linarith) N q w ω s
  rw [hEq,moment_finiteLp p (by linarith) _ (fun s => mul_nonneg (by norm_num) (hF s)),
    finiteLp_scale p (by linarith) 2 (by norm_num) F hF]
  have hnon : 0 ≤ finiteLp p F := Real.rpow_nonneg (div_nonneg (sum_nonneg fun x _ => Real.rpow_nonneg (hF x) _) (Nat.cast_nonneg _)) _
  have hh := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2)
  have hpower := Real.rpow_le_rpow (mul_nonneg (by norm_num) hnon) hh (by linarith : 0 ≤ p)
  have hP : 0 ≤ powerMoment p g := sum_nonneg fun j _ => div_nonneg (sum_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
  change (2*finiteLp p F)^p ≤ (2*largeSeriesConstant p (enlargedIncidenceConstant p C k0))^p * powerMoment p g
  by_cases h : powerMoment p g = 0
  · rw [h,Real.zero_rpow (by positivity : (1/p:ℝ) ≠ 0),mul_zero,mul_zero,
      Real.zero_rpow (by linarith : p ≠ 0)] at hpower
    simpa [h] using hpower
  · have hp' : 0 < (powerMoment p g)^(1/p) := Real.rpow_pos_of_pos (lt_of_le_of_ne hP (Ne.symm h)) _
    have hconst : 0 ≤ 2*largeSeriesConstant p (enlargedIncidenceConstant p C k0) :=
      mul_nonneg (by norm_num) (nonneg_of_mul_nonneg_left (hnon.trans he) hp')
    refine hpower.trans_eq ?_
    rw [← mul_assoc,Real.mul_rpow hconst (Real.rpow_nonneg hP _),← Real.rpow_mul hP,
      show 1/p*p=1 by field_simp,Real.rpow_one]

#print axioms pointEnvelope_eq
#print axioms pointEnvelope_moment
end
end RosWeighted
