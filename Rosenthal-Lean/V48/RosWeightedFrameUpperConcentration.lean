import RosWeightedFrameTruncatedMGF
import RosWeightedPhaseConcrete
open Finset
namespace RosWeighted
noncomputable section

theorem frame_product_mgf {A I : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype I] [DecidableEq I] (f : I → A → ℝ) :
    finiteMean (fun ω : I → A => Real.exp (∑ i, f i (ω i))) =
      ∏ i, finiteMean (fun a => Real.exp (f i a)) := by
  classical
  unfold finiteMean
  have hf : (∑ ω : I → A, Real.exp (∑ i, f i (ω i))) =
      ∏ i, ∑ a : A, Real.exp (f i a) := by
    simp_rw [Real.exp_sum]
    rw [prod_univ_sum (fun _ : I => (univ : Finset A)) (fun i a => Real.exp (f i a))]
    simp only [Fintype.piFinset_univ]
  rw [hf,Fintype.card_pi,Nat.cast_prod,← prod_div_distrib]

theorem frame_sum_min_ge {I : Type} [Fintype I] (a : I → ℝ) (H : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hH : 0 ≤ H) (h : H ≤ ∑ i, a i) :
    H ≤ ∑ i, min (a i) H := by
  classical
  by_cases hh : ∃ i, H ≤ a i
  · obtain ⟨i,hi⟩ := hh
    have hs := single_le_sum (f := fun j => min (a j) H)
      (fun j (_ : j ∈ univ) => le_min (ha j) hH) (mem_univ i)
    dsimp only at hs
    rw [min_eq_right hi] at hs
    exact hs
  · push_neg at hh
    simpa only [fun i => min_eq_left (hh i).le] using h

theorem frame_rademacher_p_upper (p : ℝ) (hp : 2 < p) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ (k L : ℕ) (hL : 0 < L) (u : Fin k → ℝ),
      (∑ i, (u i)^2 ≤ 1) →
      RosUnion.mass (univ.filter fun ω : Fin L → (Fin k → Bool) =>
        D*(L:ℝ) ≤ ∑ s, |RosKh.S u (ω s)|^p) ≤ Real.exp (-c*(L:ℝ)^(2/p)) := by
  classical
  obtain ⟨C,hC,hmgf⟩ := frame_truncated_mgf p hp
  let D := C+1
  let c := D^(2/p-1)/16
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨D,c,by linarith,hc,?_⟩
  intro k L hL u hu
  have hLp : 0 < (L:ℝ) := by exact_mod_cast hL
  have hLT : 1 ≤ D*(L:ℝ) := one_le_mul_of_one_le_of_one_le hD (by exact_mod_cast hL)
  let H := D*(L:ℝ)
  let t := H^(2/p-1)/16
  have ht : 0 < t := by dsimp [t,H]; positivity
  let f := fun (a : Fin k → Bool) => t*min (|RosKh.S u a|^p) H
  let F := fun (ω : Fin L → (Fin k → Bool)) => ∑ s, f (ω s)
  have hsingle : finiteMean (fun a => Real.exp (f a)) ≤ Real.exp (C*t) :=
    hmgf H hLT k u hu
  have hprod : finiteMean (fun ω => Real.exp (F ω)) ≤ Real.exp ((L:ℝ)*C*t) := by
    rw [frame_product_mgf (fun _ : Fin L => f)]
    calc
      _ ≤ ∏ _ : Fin L, Real.exp (C*t) := by
        apply prod_le_prod
        · intro i hi
          unfold finiteMean
          positivity
        · exact fun _ _ => hsingle
      _ = _ := by rw [← Real.exp_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; congr 1; ring
  have hmark := finite_exp_markov F (t*H) ((L:ℝ)*C*t) hprod
  have hsubset : (univ.filter fun ω : Fin L → (Fin k → Bool) =>
        D*(L:ℝ) ≤ ∑ s, |RosKh.S u (ω s)|^p) ⊆ univ.filter fun ω => t*H ≤ F ω := by
    intro ω hω
    simp only [mem_filter,mem_univ,true_and] at hω ⊢
    have hh := frame_sum_min_ge (fun s => |RosKh.S u (ω s)|^p) H
      (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (by dsimp [H]; positivity) hω
    exact mul_le_mul_of_nonneg_left hh ht.le |>.trans_eq (by dsimp [F,f]; rw [mul_sum])
  have hmass := div_le_div_of_nonneg_right (show ((univ.filter fun ω : Fin L → (Fin k → Bool) =>
        D*(L:ℝ) ≤ ∑ s, |RosKh.S u (ω s)|^p).card:ℝ) ≤
      ((univ.filter fun ω => t*H ≤ F ω).card:ℝ) by exact_mod_cast card_le_card hsubset)
      (Nat.cast_nonneg (Fintype.card (Fin L → (Fin k → Bool))))
  refine hmass.trans (hmark.trans_eq ?_)
  congr 1
  have hscale : t*(L:ℝ) = c*(L:ℝ)^(2/p) := by
    dsimp [t,H,c]
    rw [Real.mul_rpow (by linarith : 0 ≤ D) hLp.le]
    rw [show (2/p:ℝ) = (2/p-1)+1 by ring,Real.rpow_add_one hLp.ne']
    ring
  calc
    _ = -t*(L:ℝ) := by dsimp [H,D]; ring
    _ = _ := by rw [neg_mul,hscale]; ring

#print axioms frame_product_mgf
#print axioms frame_rademacher_p_upper
end
end RosWeighted
