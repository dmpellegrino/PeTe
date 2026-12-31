import RosWeightedSmallFin
open Finset
namespace RosWeighted
noncomputable section

theorem length_sum_from_budget (p : ℝ) (hp : 2 < p) (M J : ℕ) (hM : 0 < M)
    (l : Fin J → ℕ) (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M)
    (hbudget : ∑ j, ((l j:ℝ)/M)^(1/(p-1)) ≤ 1) :
    ∑ j, l j ≤ M := by
  have hm0 : (0:ℝ) < M := by exact_mod_cast hM
  have hh : (∑ j, (l j:ℝ)/M) ≤ 1 := by
    refine (sum_le_sum fun j _ => ?_).trans hbudget
    have h1 : (l j:ℝ)/M ≤ 1 := (div_le_one hm0).mpr (by exact_mod_cast Nat.le_of_dvd hM (hd j))
    have h0 : 0 < (l j:ℝ)/M := div_pos (by exact_mod_cast hl j) hm0
    have he : 1/(p-1) ≤ 1 := (div_le_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h0 h1 he
  rw [← sum_div,div_le_one hm0] at hh
  exact_mod_cast hh

/-- A common good event for the complex version of V48's tail lemma.
The constant is independent of the number and sizes of the lists. -/
theorem RosenthalV48_tail_complex (p : ℝ) (hp : 2 < p) :
    ∃ H C : ℝ, 0 < H ∧ 0 ≤ C ∧
    ∀ (M J : ℕ) (hM : 0 < M) (l : Fin J → ℕ)
      (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M) (hmono : Antitone l)
      (hbudget : ∑ j, ((l j:ℝ)/M)^(1/(p-1)) ≤ 1)
      (q : (j : Fin J) → Fin M → Fin (l j))
      (hq : ∀ j a, (univ.filter fun s => q j s = a).card = M/l j),
      letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
      ∃ E : Finset (PhaseSpace (Fin J) (Fin M)), RosUnion.mass E ≤ 1/4 ∧
        ∀ ω ∉ E, ∀ w : (j : Fin J) → Fin (l j) → ℂ,
          powerMoment 2 (fun j x => ‖w j x‖) ≤ 1 →
          ∀ m : ℕ, tailMoment p (H*((2:ℝ)^m)^(1-rosenthalGamma p))
            (fun s => ‖phaseRow (fun i x => w i (q i x)) ω s‖) ≤
            C*(powerMoment p (fun j x => ‖w j x‖)+((2:ℝ)^m)^(1-p*rosenthalGamma p)) := by
  classical
  let gamma := rosenthalGamma p
  obtain ⟨hg,hg2,hpg⟩ := rosenthalGamma_bounds p hp
  have hg1 : gamma < 1 := by dsimp [gamma]; linarith
  have hd0 : 0 < 1-2*gamma := by dsimp [gamma]; linarith
  have hd1 : 1-2*gamma < 1 := by dsimp [gamma]; linarith
  obtain ⟨Cinc,hCinc,k0,hk0,hinc⟩ := RosenthalV48_incidence p (1-2*gamma) hp hd0 hd1
  let A := roundingEntropyConstant p+p+9
  have hA : 0 ≤ A := by
    have hq : (2:ℝ)^((2-p)/2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hk : 0 ≤ roundingEntropyConstant p := by
      unfold roundingEntropyConstant
      have heps : 0 < (p-2)/2 := by linarith
      exact div_nonneg (by positivity) (sub_nonneg.mpr hq.le)
    dsimp [A]; linarith
  let D := largePrefixConstant gamma+2*A+5
  have hD : 0 < D := by
    have hq : (2:ℝ)^(-(1-gamma)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hh : 0 ≤ largePrefixConstant gamma := div_nonneg (by norm_num) (sub_nonneg.mpr hq.le)
    dsimp [D]; linarith
  let Cenv := (2*largeSeriesConstant p (enlargedIncidenceConstant p Cinc k0))^p
  let Ctail := dyadicTailConstant p gamma D
  let C := (2:ℝ)^p*max Cenv Ctail
  have hCenv : 0 ≤ Cenv := by
    dsimp [Cenv]
    -- positivity of the explicit large-series constant
    have hp0 : 0 < p := by linarith
    have hp1 : 0 < p-1 := by linarith
    have hq1 : (2:ℝ)^(-1/p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hp0)
    have hq2 : (2:ℝ)^(-(1/(p/(p-1)))) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (by positivity))
    have hden1 : 0 < 1-(2:ℝ)^(-1/p) := sub_pos.mpr hq1
    have hden2 : 0 < 1-(2:ℝ)^(-(1/(p/(p-1)))) := sub_pos.mpr hq2
    have hDinc : 0 ≤ enlargedIncidenceConstant p Cinc k0 := hCinc.le.trans (le_max_left _ _)
    unfold largeSeriesConstant tailSeriesConstant
    positivity
  have hC : 0 ≤ C := mul_nonneg (by positivity) (hCenv.trans (le_max_left _ _))
  refine ⟨2*D,C,by positivity,hC,?_⟩
  intro M J hM l hl hd hmono hbudget q hq
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  have hL := length_sum_from_budget p hp M J hM l hl hd hbudget
  obtain ⟨E,hE,hincgood⟩ := hinc M J hM l hl hd q hq hL
  obtain ⟨K,hK⟩ := terminal_scale M hM p (by linarith)
  obtain ⟨L,hL'⟩ := pow_unbounded_of_one_lt J (by decide : 1 < (2:ℕ))
  let F := smallFinBad q K p A gamma
  have hF : RosUnion.mass F ≤ 1/15 := smallFinBad_mass q K L p A gamma hM hp
    (by dsimp [gamma]; linarith) le_rfl hL' hmono hbudget
  refine ⟨(E ×ˢ univ) ∪ F,join_small_large_events E F hE hF,?_⟩
  intro ω hω w hV m
  have hωE : ω.1 ∉ E := fun h => hω (mem_union.mpr (Or.inl (mem_product.mpr ⟨h,mem_univ _⟩)))
  have hωF : ω ∉ F := fun h => hω (mem_union.mpr (Or.inr h))
  have hinc' := hincgood ω.1 hωE
  have hinc'' : ∀ k ≥ k0, ∀ B : (j : Fin J) → Finset (Fin (l j)),
      targetDensity B ≤ (2*(k:ℝ))^(2*gamma) →
      ((univ.filter fun s : Fin M => 2*k ≤
        (univ.filter fun j => q j (ω.1 j s) ∈ B j).card).card : ℝ) ≤
        Cinc*((M:ℝ)*targetDensity B/(2*(k:ℝ))^(p+1) +
          (targetSize (tailTarget k B):ℝ)/(2*(k:ℝ))) := by
    intro k hk B hB
    have hh := hinc' k hk B (by simpa only [show 1-(1-2*gamma)=2*gamma by ring] using hB)
    simpa [hitLists,liftedTarget] using hh
  have hEbound := pointEnvelope_moment p gamma Cinc hp hCinc.le hM hl hd hmono hbudget
    q hq w hV k0 ω hinc'' L hL'.le
  have hP : 0 ≤ powerMoment p (fun j x => ‖w j x‖) :=
    sum_nonneg fun j _ => div_nonneg (sum_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
  have ht := tail_assembly p gamma A (powerMoment p (fun j x => ‖w j x‖)) Cenv hp hg.le hg1 hpg L K
    (by simpa using hL'.le) (fun i x => w i (q i x)) ω hD hEbound
    (fun a ha => by simpa using smallFin_good q w K p A gamma hM hl hd hq hV ω hωF a ha)
    (by simpa using hK) hP hCenv m
  change tailMoment p ((2*D)*((2:ℝ)^m)^(1-gamma)) _ ≤ C*_
  rw [mul_assoc]
  refine ht.trans ?_
  change (2:ℝ)^p*(Cenv*powerMoment p (fun j x => ‖w j x‖)+Ctail*((2:ℝ)^m)^(1-p*gamma)) ≤
    (2:ℝ)^p*max Cenv Ctail*(powerMoment p (fun j x => ‖w j x‖)+((2:ℝ)^m)^(1-p*gamma))
  calc
    _ ≤ (2:ℝ)^p*(max Cenv Ctail*powerMoment p (fun j x => ‖w j x‖)+
          max Cenv Ctail*((2:ℝ)^m)^(1-p*gamma)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left Cenv Ctail) hP)
        (mul_le_mul_of_nonneg_right (le_max_right Cenv Ctail) (by positivity))) (by positivity)
    _ = _ := by ring

#print axioms RosenthalV48_tail_complex
end
end RosWeighted
