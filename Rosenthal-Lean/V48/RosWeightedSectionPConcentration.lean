import RosWeightedSectionRefinedMGF
open Finset
namespace RosWeighted
noncomputable section

def sectionRowMean {k : ℕ} (p : ℝ) (u : Fin k → ℝ) : ℝ :=
  finiteMean (fun ε => |RosKh.S u ε|^p)

theorem section_row_mean_bound (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (u : Fin k → ℝ), ∑ i, u i^2 ≤ 1 → sectionRowMean p u ≤ C := by
  obtain ⟨C,hC,hkh⟩ := RosKh.real p hp
  refine ⟨C,hC,?_⟩
  intro k u hu
  have hc : 0 < (Fintype.card (Fin k → Bool):ℝ) := by exact_mod_cast Fintype.card_pos
  have hh := hkh k u
  have hpow := Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) hu (show 0 ≤ p/2 by positivity)
  rw [Real.one_rpow] at hpow
  have hbound := hh.trans (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (Fintype.card (Fin k → Bool):ℝ)*C))
  rw [mul_one] at hbound
  unfold sectionRowMean finiteMean
  apply (div_le_iff₀ hc).2
  simpa only [RosKh.S,RosKh.term,mul_comm] using hbound

theorem section_p_upper_concentration (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k L : ℕ) (u : Fin k → ℝ) (δ H t : ℝ),
      ∑ i, u i^2 ≤ 1 → 0 < δ → 0 < H → 0 < t → t ≤ H^(2/p-1)/16 →
      (sectionRowMean p u + δ)*(L:ℝ) ≤ H →
      RosUnion.mass (univ.filter fun ω : Fin L → (Fin k → Bool) =>
        (sectionRowMean p u + δ)*(L:ℝ) ≤ ∑ s, |RosKh.S u (ω s)|^p)
        ≤ Real.exp ((L:ℝ)*(-t*δ+C*t^2)) := by
  classical
  obtain ⟨C,hC,hmgf⟩ := section_refined_upper_mgf p hp
  refine ⟨C,hC,?_⟩
  intro k L u δ H t hu hδ hH ht htH hthreshold
  let μ := sectionRowMean p u
  have hμ : 0 ≤ μ := by dsimp [μ,sectionRowMean,finiteMean]; positivity
  let f := fun a : Fin k → Bool => t*min (|RosKh.S u a|^p) H
  let F := fun ω : Fin L → (Fin k → Bool) => ∑ s, f (ω s)
  have hsingle : finiteMean (fun a => Real.exp (f a)) ≤ Real.exp (t*μ+C*t^2) :=
    hmgf H t hH ht.le htH k u hu
  have hprod : finiteMean (fun ω => Real.exp (F ω)) ≤ Real.exp ((L:ℝ)*(t*μ+C*t^2)) := by
    rw [frame_product_mgf (fun _ : Fin L => f)]
    calc
      _ ≤ ∏ _ : Fin L, Real.exp (t*μ+C*t^2) := by
        apply prod_le_prod
        · intro i hi; unfold finiteMean; positivity
        · exact fun _ _ => hsingle
      _ = _ := by rw [← Real.exp_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have hmark := finite_exp_markov F (t*((μ+δ)*(L:ℝ))) ((L:ℝ)*(t*μ+C*t^2)) hprod
  have hsubset : (univ.filter fun ω : Fin L → (Fin k → Bool) =>
      (μ+δ)*(L:ℝ) ≤ ∑ s, |RosKh.S u (ω s)|^p) ⊆ univ.filter fun ω => t*((μ+δ)*(L:ℝ)) ≤ F ω := by
    intro ω hω
    simp only [mem_filter,mem_univ,true_and] at hω ⊢
    have hh := frame_sum_min_ge (fun s => |RosKh.S u (ω s)|^p) ((μ+δ)*(L:ℝ))
      (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity) hω
    have hh' := hh.trans (sum_le_sum fun s _ => min_le_min_left _ hthreshold)
    exact (mul_le_mul_of_nonneg_left hh' ht.le).trans_eq (by dsimp [F,f]; rw [mul_sum])
  have hmass := div_le_div_of_nonneg_right (show ((univ.filter fun ω : Fin L → (Fin k → Bool) =>
      (μ+δ)*(L:ℝ) ≤ ∑ s, |RosKh.S u (ω s)|^p).card:ℝ) ≤
      ((univ.filter fun ω => t*((μ+δ)*(L:ℝ)) ≤ F ω).card:ℝ) by exact_mod_cast card_le_card hsubset)
      (Nat.cast_nonneg (Fintype.card (Fin L → (Fin k → Bool))))
  exact hmass.trans (hmark.trans_eq (by congr 1; ring))

theorem section_p_lower_concentration (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k L : ℕ) (u : Fin k → ℝ) (δ t : ℝ),
      ∑ i, u i^2 ≤ 1 → 0 < δ → 0 < t →
      RosUnion.mass (univ.filter fun ω : Fin L → (Fin k → Bool) =>
        (∑ s, |RosKh.S u (ω s)|^p) ≤ (sectionRowMean p u - δ)*(L:ℝ))
        ≤ Real.exp ((L:ℝ)*(-t*δ+C*t^2)) := by
  classical
  obtain ⟨C,hC,hmgf⟩ := section_refined_lower_mgf p hp
  refine ⟨C,hC,?_⟩
  intro k L u δ t hu hδ ht
  let μ := sectionRowMean p u
  let f := fun a : Fin k → Bool => -t*|RosKh.S u a|^p
  let F := fun ω : Fin L → (Fin k → Bool) => ∑ s, f (ω s)
  have hsingle : finiteMean (fun a => Real.exp (f a)) ≤ Real.exp (-t*μ+C*t^2) :=
    hmgf t ht.le k u hu
  have hprod : finiteMean (fun ω => Real.exp (F ω)) ≤ Real.exp ((L:ℝ)*(-t*μ+C*t^2)) := by
    rw [frame_product_mgf (fun _ : Fin L => f)]
    calc
      _ ≤ ∏ _ : Fin L, Real.exp (-t*μ+C*t^2) := by
        apply prod_le_prod
        · intro i hi; unfold finiteMean; positivity
        · exact fun _ _ => hsingle
      _ = _ := by rw [← Real.exp_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have hmark := finite_exp_markov F (-t*((μ-δ)*(L:ℝ))) ((L:ℝ)*(-t*μ+C*t^2)) hprod
  have he : (univ.filter fun ω : Fin L → (Fin k → Bool) =>
      (∑ s, |RosKh.S u (ω s)|^p) ≤ (μ-δ)*(L:ℝ)) = univ.filter fun ω => -t*((μ-δ)*(L:ℝ)) ≤ F ω := by
    ext ω
    simp only [mem_filter,mem_univ,true_and,F,f,← mul_sum,neg_mul,← sum_neg_distrib,← mul_sum,neg_le_neg_iff]
    rw [sum_neg_distrib,← mul_sum,neg_le_neg_iff]
    exact (mul_le_mul_left ht).symm
  change RosUnion.mass (univ.filter fun ω : Fin L → (Fin k → Bool) =>
      (∑ s, |RosKh.S u (ω s)|^p) ≤ (μ-δ)*(L:ℝ)) ≤ _
  rw [he]
  exact hmark.trans_eq (by congr 1; ring)

#print axioms section_p_upper_concentration
#print axioms section_p_lower_concentration
end
end RosWeighted
