import RosWeightedPaddedUniform
open Finset
namespace RosWeighted
noncomputable section
variable {X I : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype I] [DecidableEq I]

theorem balanced_mean {M l : ℕ} (hM : 0 < M) (hl : 0 < l) (hd : l ∣ M)
    (q : Fin M → Fin l) (hq : ∀ a, (univ.filter fun s => q s = a).card = M/l)
    (f : Fin l → ℝ) :
    (∑ s : Fin M, f (q s))/(M:ℝ) = (∑ a : Fin l, f a)/(l:ℝ) := by
  classical
  have hf := sum_fiberwise_eq_sum_filter (univ : Finset (Fin M)) (univ : Finset (Fin l)) q
    (fun s => f (q s))
  have hs : (∑ a : Fin l, ∑ s ∈ univ.filter (fun s => q s = a), f (q s)) =
      ∑ a : Fin l, ((M/l:ℕ):ℝ)*f a := by
    apply sum_congr rfl
    intro a ha
    rw [← hq a]
    calc
      _ = ∑ s ∈ univ.filter (fun s => q s = a), f a := by
        apply sum_congr rfl
        intro s hs
        rw [(mem_filter.mp hs).2]
      _ = _ := by simp [nsmul_eq_mul]
  rw [hs,← mul_sum] at hf
  simp at hf
  rw [← hf,Nat.cast_div hd (Nat.cast_ne_zero.mpr hl.ne')]
  field_simp [Nat.cast_ne_zero.mpr hM.ne',Nat.cast_ne_zero.mpr hl.ne']
  <;> ring

theorem roundComplex_norm_le (d : ℝ) (hd : 0 < d) (z : ℂ) :
    ‖roundComplex d z‖ ≤ ‖z‖ := by
  nlinarith [roundComplex_mass d hd z,norm_nonneg (roundComplex d z),norm_nonneg z]

theorem rounded_admissible (w : I → X → ℂ) (d : I → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (hd : ∀ i, 0 < d i) (hw : admissibleSmall b w) :
    admissibleSmall b (fun i x => roundComplex (d i) (w i x)) := by
  refine ⟨fun i x => (mul_le_mul_of_nonneg_left (roundComplex_norm_le (d i) (hd i) (w i x)) hb).trans (hw.1 i x),?_⟩
  exact (sum_le_sum fun i _ =>
    div_le_div_of_nonneg_right (sum_le_sum fun x _ => roundComplex_mass (d i) (hd i) (w i x))
      (Nat.cast_nonneg _)).trans hw.2

def clipped (B : ℝ) (z : ℂ) : ℂ := if ‖z‖ ≤ B then z else 0

theorem clipped_norm_le (B : ℝ) (hB : 0 ≤ B) (z : ℂ) :
    ‖clipped B z‖ ≤ B ∧ ‖clipped B z‖ ≤ ‖z‖ := by
  unfold clipped
  split <;> simp_all

theorem rounded_mem_of_mass (l : I → ℕ) (d : I → ℝ) (B b : ℝ)
    (q : (i : I) → X → Fin (l i)) (w : (i : I) → Fin (l i) → ℂ)
    (hd : ∀ i, 0 < d i) (hB : 0 ≤ B) (hb : 0 ≤ b) (hBb : b*B ≤ 1)
    (hmass : (∑ i, (∑ x, ‖w i (q i x)‖^2)/(Fintype.card X:ℝ)) ≤ 1) :
    (fun i x => roundComplex (d i) (clipped B (w i (q i x)))) ∈ roundedFamily l d B b q := by
  apply roundedFamily_mem l d B b q (fun i x => clipped B (w i x)) hd
    (fun i x => (clipped_norm_le B hB _).1)
  apply rounded_admissible _ _ b hb hd
  refine ⟨fun i x => (mul_le_mul_of_nonneg_left (clipped_norm_le B hB _).1 hb).trans hBb,?_⟩
  refine (sum_le_sum fun i _ => div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_)
    (Nat.cast_nonneg _)).trans hmass
  exact pow_le_pow_left₀ (norm_nonneg _) (clipped_norm_le B hB _).2 2

#print axioms balanced_mean
#print axioms rounded_mem_of_mass
end
end RosWeighted
