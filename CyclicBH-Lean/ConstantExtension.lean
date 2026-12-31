import CyclicBH_V07

/-!
A strict improvement of the explicit numerical majorant in V07. This is
still not the leading asymptotic constant from the published Theorem A.
-/

namespace CyclicBH
open Finset

lemma growthImproved (q d m j : ℕ) (hd : 2 ≤ d) (hp : 0 < m) (hj : m ≤ j)
    (hu : j ≤ 2*m) (hdj : j ≤ d)
    (h1 : (d:ℝ)/m ≤ 2*Real.sqrt (d * Real.log (2*(d:ℝ)+1)))
    (h2 : (m:ℝ)*Real.log (2*(d:ℝ)+1) ≤ 2*Real.sqrt (d * Real.log (2*(d:ℝ)+1))) :
    loss q d j * loss q j 1 ≤ Real.exp ((42 + 12*Real.log ((q:ℝ)+2))*
      Real.sqrt (d * Real.log (2*(d:ℝ)+1))) := by
  have hjp := hp.trans_le hj
  have hdp := hjp.trans_le hdj
  have hld : 0 < loss q d j := by unfold loss; positivity
  have hlj : 0 < loss q j 1 := by unfold loss; positivity
  apply (Real.log_le_iff_le_exp (mul_pos hld hlj)).mp
  rw [Real.log_mul hld.ne' hlj.ne']
  refine (add_le_add (log_loss q d j hjp hdj) (log_loss_one q j hjp)).trans ?_
  let L := Real.log (2*(d:ℝ)+1)
  let R := Real.sqrt (d * L)
  let Q := Real.log ((q:ℝ)+2)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogtwo : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hL : 1 ≤ L := by
    have h4 : Real.log (2:ℝ) + Real.log 2 ≤ L := by
      rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
      exact Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hQ : 0 ≤ Q := Real.log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) q)])
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hp
  have hju : (j : ℝ) ≤ 2*m := by exact_mod_cast hu
  have hjR : (j : ℝ) ≤ 4*R := by
    change (m:ℝ)*L ≤ 2*R at h2
    linarith only [hju, h2, mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) m)]
  have hLR : L ≤ 2*R := by
    exact (le_mul_of_one_le_left hL0 hm').trans h2
  have hjL : (j:ℝ)*L ≤ 4*R := by
    change (m:ℝ)*L ≤ 2*R at h2
    linarith only [mul_le_mul_of_nonneg_right hju hL0, h2]
  have hr : (d:ℝ)/j ≤ 2*R :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hj)).trans h1
  change 2*d/(j:ℝ)*Q + L + j + 2*j*L + (2*Q + 7)*j ≤ (42 + 12*Q)*R
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_right hr hQ, hLR, hjR, hjL,
    mul_le_mul_of_nonneg_right hjR hQ, mul_nonneg hQ hR, hR]


noncomputable def boundImproved (q k d : ℕ) : ℝ :=
  Real.exp ((42 + 12*Real.log ((q:ℝ)+2))*Real.sqrt (d * Real.log (2*(d:ℝ)+1))) *
    (1+4*(k : ℝ)*q)

variable {G K : Type} [Fintype G] [AddGroup G] [Fintype K] [Zero K] [DecidableEq K]
variable (χ : K → G → ℂ) (hi : Function.Injective χ) (hz : χ 0 = 1)
    (ha : ∀ k x y, χ k (x+y) = χ k x * χ k y) (hn : ∀ k x, ‖χ k x‖ = 1)
include hi hz ha hn
theorem subexponentialBHImproved (n d : ℕ) (hd : 2 ≤ d) :
    BH χ n d (boundImproved (Fintype.card G) (Fintype.card K) d) := by
  obtain ⟨m,hp,hm,h1,h2⟩ := optimalBlock d hd
  obtain ⟨v,hv,hj⟩ := balancedBlocks d m hp hm
  haveI : NeZero (d/m) := ⟨(Nat.div_pos hm hp).ne'⟩
  have hpj (j) := hp.trans_le (hj j).1
  let A := 1+4*(Fintype.card K : ℝ)*Fintype.card G
  have hA : 0 < A := by unfold A; positivity
  have hB (j) := mul_pos (loss_pos (Fintype.card G) (v j) 1 (by decide) (hpj j)) hA
  refine recurrence χ hi hz ha hn (by omega) v hv hpj _ hB
    (fun j => coarse χ hi hz ha hn n (v j) (hpj j)) _ (by unfold boundImproved; positivity) ?_
  intro j
  have hdj : v j ≤ d := by rw [← hv]; exact single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ j)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (growthImproved _ d m (v j) hd hp (hj j).1 (hj j).2 hdj h1 h2) hA.le

end CyclicBH

namespace CyclicBH
open Finset
variable (q : ℕ) [NeZero q]

theorem allDegreesImproved (n d : ℕ) (hd : 0 < d) : BH (cyc q) n d (boundImproved q q d) := by
  by_cases h : 2 ≤ d
  · simpa only [ZMod.card] using subexponentialBHImproved (cyc q) (cyc_inj q) (cyc_zero q)
      (cyc_add q) (cyc_norm q) n d h
  have hd1 : d = 1 := by omega
  subst d
  intro a hs M hM hf
  have H := initial (cyc q) (cyc_inj q) (cyc_zero q) (cyc_add q) (cyc_norm q) n a hs M hM hf
  rw [ZMod.card] at H
  refine H.trans (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right ?_ hM.le) (by positivity))
  unfold boundImproved
  apply le_mul_of_one_le_left (by positivity)
  apply Real.one_le_exp_iff.mpr
  have hl : 0 ≤ Real.log ((q : ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
  positivity

theorem cyclicInteractionImproved {n d : ℕ} (hd : 0 < d) (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card ≤ d) :
    (∑ p, ‖fourier (cyc q) f p‖ ^ (2*(d : ℝ)/(d+1))) ^ (2*(d : ℝ)/(d+1))⁻¹ ≤
      boundImproved q q d * ‖f‖ := by
  have hp : 0 < 2*(d : ℝ)/(d+1) := by positivity
  by_cases h : f = 0
  · subst f
    simp [fourier, Real.zero_rpow hp.ne']; rw [Real.zero_rpow (by positivity)]
  have hh := allDegreesImproved q n d hd (fourier (cyc q) f) hs ‖f‖ (norm_pos_iff.mpr h)
    (fun z => by
      rw [fourierInversion (cyc q) (cyc_inj q) (cyc_add q) (cyc_norm q)
        (fun a b => by unfold cyc; rw [mul_comm a b]) f z]
      exact norm_le_pi_norm f z)
  have hnn : 0 ≤ boundImproved q q d * ‖f‖ := by unfold boundImproved; positivity
  exact (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
    hh (inv_pos.mpr hp).le).trans_eq (Real.rpow_rpow_inv hnn hp.ne')

theorem cyclicTotalDegreeImproved {n d : ℕ} (hd : 0 < d) (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → ∑ i, (p i).val ≤ d) :
    (∑ p, ‖fourier (cyc q) f p‖ ^ (2*(d : ℝ)/(d+1))) ^ (2*(d : ℝ)/(d+1))⁻¹ ≤
      boundImproved q q d * ‖f‖ := by
  apply cyclicInteractionImproved q hd f
  intro p h
  refine le_trans ?_ (hs p h)
  calc
    (supp p).card = ∑ _i ∈ supp p, 1 := by simp
    _ ≤ ∑ i ∈ supp p, (p i).val := by
      apply sum_le_sum
      intro i hi
      exact Nat.pos_of_ne_zero (fun he => (mem_filter.mp hi).2 ((ZMod.val_eq_zero _).mp he))
    _ ≤ ∑ i, (p i).val := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

omit [NeZero q] in
theorem boundRootImproved (k : ℕ) :
    Filter.Tendsto (fun d : ℕ => (boundImproved q k d) ^ (1 / (d:ℝ))) Filter.atTop (nhds 1) :=
  rootLimit (1+4*(k : ℝ)*q) (42+12*Real.log ((q:ℝ)+2)) (by positivity)


end CyclicBH
#print axioms CyclicBH.cyclicInteractionImproved
#print axioms CyclicBH.cyclicTotalDegreeImproved
#print axioms CyclicBH.boundRootImproved
