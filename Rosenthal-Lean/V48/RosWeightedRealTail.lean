import RosWeightedRealPhase
open Finset
namespace RosWeighted
noncomputable section
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]

def realBad (E : Finset (PhaseSpace I X)) : Finset (RealPhaseSpace I X) :=
  open Classical in univ.filter fun ω => ∀ a : I × X → Fin 2, (phaseSplit I X).symm (ω,a) ∈ E

theorem product_event_mass {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Nonempty V]
    (E : Finset U) : RosUnion.mass (E ×ˢ (univ : Finset V)) = RosUnion.mass E := by
  unfold RosUnion.mass
  rw [card_product,card_univ,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  have hc : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_div_mul_right _ _ hc

theorem realBad_mass (E : Finset (PhaseSpace I X)) :
    RosUnion.mass (realBad E) ≤ RosUnion.mass E := by
  classical
  have hs : realBad E ×ˢ (univ : Finset (I × X → Fin 2)) ⊆ E.map (phaseSplit I X).toEmbedding := by
    intro ω hω
    have h := (mem_filter.mp (mem_product.mp hω).1).2 ω.2
    exact mem_map.mpr ⟨(phaseSplit I X).symm ω,h,(phaseSplit I X).apply_symm_apply ω⟩
  have hmono : RosUnion.mass (realBad E ×ˢ (univ : Finset (I × X → Fin 2))) ≤
      RosUnion.mass (E.map (phaseSplit I X).toEmbedding) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hs) (Nat.cast_nonneg _)
  rw [product_event_mass,mass_map_equiv] at hmono
  exact hmono

theorem realGood_lift (E : Finset (PhaseSpace I X)) (ω : RealPhaseSpace I X) (hω : ω ∉ realBad E) :
    ∃ σ : PhaseSpace I X, σ ∉ E ∧ (phaseSplit I X σ).1 = ω := by
  classical
  have h : ¬ ∀ a : I × X → Fin 2, (phaseSplit I X).symm (ω,a) ∈ E :=
    fun hh => hω (mem_filter.mpr ⟨mem_univ _,hh⟩)
  push_neg at h
  obtain ⟨a,ha⟩ := h
  exact ⟨_,ha,by rw [(phaseSplit I X).apply_symm_apply]⟩

theorem tailMoment_domination (p H : ℝ) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (T U : X → ℝ) (hT : ∀ s, 0 ≤ T s) (hU : ∀ s, 0 ≤ U s)
    (hle : ∀ s, T s ≤ 2*U s) :
    tailMoment p (2*H) T ≤ (2:ℝ)^p * tailMoment p H U := by
  unfold tailMoment
  rw [← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro s hs
  by_cases ht : 2*H < T s
  · have hu : H < U s := by linarith [hle s]
    rw [if_pos ht,if_pos hu,← Real.mul_rpow (by norm_num) (hU s)]
    exact Real.rpow_le_rpow (hT s) (hle s) hp
  · rw [if_neg ht]
    apply mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    split
    · exact Real.rpow_nonneg (hU s) _
    · exact le_rfl

theorem RosenthalV48_tail_real (p : ℝ) (hp : 2 < p) :
    ∃ H C : ℝ, 0 < H ∧ 0 ≤ C ∧
    ∀ (M J : ℕ) (hM : 0 < M) (l : Fin J → ℕ)
      (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M) (hmono : Antitone l)
      (hbudget : ∑ j, ((l j:ℝ)/M)^(1/(p-1)) ≤ 1)
      (q : (j : Fin J) → Fin M → Fin (l j))
      (hq : ∀ j a, (univ.filter fun s => q j s = a).card = M/l j),
      letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
      ∃ E : Finset (RealPhaseSpace (Fin J) (Fin M)), RosUnion.mass E ≤ 1/4 ∧
        ∀ ω ∉ E, ∀ w : (j : Fin J) → Fin (l j) → ℝ,
          powerMoment 2 (fun j x => |w j x|) ≤ 1 →
          ∀ m : ℕ, tailMoment p (H*((2:ℝ)^m)^(1-rosenthalGamma p))
            (fun s => |realPhaseRow (fun i x => w i (q i x)) ω s|) ≤
            C*(powerMoment p (fun j x => |w j x|)+((2:ℝ)^m)^(1-p*rosenthalGamma p)) := by
  obtain ⟨H,C,hH,hC,hgood⟩ := RosenthalV48_tail_complex p hp
  refine ⟨2*H,(2:ℝ)^p*C,by positivity,by positivity,?_⟩
  intro M J hM l hl hd hmono hbudget q hq
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  obtain ⟨E,hE,hc⟩ := hgood M J hM l hl hd hmono hbudget q hq
  refine ⟨realBad E,(realBad_mass E).trans hE,?_⟩
  intro ω hω w hV m
  obtain ⟨σ,hσ,hproj⟩ := realGood_lift E ω hω
  let z := fun (j : Fin J) (x : Fin (l j)) => (w j x:ℂ)
  have hz : powerMoment 2 (fun j x => ‖z j x‖) ≤ 1 := by
    simpa [z,Complex.norm_real,Real.norm_eq_abs] using hV
  have ht := hc σ hσ z hz m
  have hdom : ∀ s, |realPhaseRow (fun i x => w i (q i x)) ω s| ≤
      2*‖phaseRow (fun i x => z i (q i x)) σ s‖ := by
    intro s
    rw [← hproj]
    exact realPhaseRow_domination _ σ s
  have htail := tailMoment_domination p (H*((2:ℝ)^m)^(1-rosenthalGamma p)) (by linarith)
    (by positivity) _ _ (fun s => abs_nonneg _) (fun s => norm_nonneg _) hdom
  rw [mul_assoc]
  refine htail.trans ?_
  simpa [z,Complex.norm_real,Real.norm_eq_abs,mul_assoc] using
    mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) p)

#print axioms realBad_mass
#print axioms RosenthalV48_tail_real
end
end RosWeighted
