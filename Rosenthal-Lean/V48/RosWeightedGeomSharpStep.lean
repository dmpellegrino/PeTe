import RosWeightedGeomExtremes
import RosWeightedSymmetricLower
import RosWeightedCostScale
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

def geomStep (n l : ℕ) (a : ℝ) : Fin n→ℝ := fun i => if i.val<l then a else 0

theorem geomStep_nonneg (n l : ℕ) (a : ℝ) (ha : 0≤a) : ∀ i, 0≤geomStep n l a i := by
  intro i
  unfold geomStep
  split <;> first | exact ha | exact le_rfl

theorem geomStep_le_one (n l : ℕ) (a : ℝ) (ha : a≤1) : ∀ i, geomStep n l a i≤1 := by
  intro i
  unfold geomStep
  split <;> linarith

theorem geomStep_antitone (n l : ℕ) (a : ℝ) (ha : 0≤a) : Antitone (geomStep n l a) := by
  intro i j hij
  unfold geomStep
  have hh : i.val≤j.val := hij
  split <;> split <;> simp_all <;> omega

theorem geomStep_sum_pow (n l k : ℕ) (hl : l≤n) (a s : ℝ) (hs : s≠0) :
    (∑ i : Fin n, if k≤ i.val then (geomStep n l a i)^s else 0) =
      ((l-k:ℕ):ℝ)*a^s := by
  have hpoint (i : Fin n) : (if k≤ i.val then (geomStep n l a i)^s else 0) =
      (if k≤ i.val ∧ i.val<l then a^s else 0) := by
    unfold geomStep
    by_cases h₁ : k≤ i.val <;> by_cases h₂ : i.val<l <;> simp [h₁,h₂,Real.zero_rpow hs]
  simp_rw [hpoint]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if k ≤ j ∧ j < l then a^s else 0) n]
  rw [← sum_filter]
  have hfilter : (range n).filter (fun i => k≤ i ∧ i<l) = Ico k l := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [hfilter,sum_const,Nat.card_Ico,nsmul_eq_mul]

theorem geomStep_mass (n l : ℕ) (hl : l≤n) (a : ℝ) :
    (∑ i, (geomStep n l a i)^2)=(l:ℝ)*a^2 := by
  have hh := geomStep_sum_pow n l 0 hl a 2 (by norm_num)
  simpa only [Nat.zero_le,if_true,Nat.sub_zero,Real.rpow_two] using hh

variable (p : ℝ≥0∞) [Fact (1≤p)]

theorem geomStep_cost (hp : 2<p.toReal) {n l : ℕ} (hl : l≤n) (a d : ℝ) (ha : 0≤a)
    (k : Fin (n+1)) :
    costAt p (geomStep n l a) d k =
      (k.val:ℝ)^(p.toReal/2)/d^p.toReal+
      ((l-k.val:ℕ):ℝ)^(p.toReal-1)*a^(2*p.toReal)/d^(2*p.toReal) := by
  unfold costAt
  rw [geomStep_sum_pow n l k.val hl a _ (div_ne_zero (by linarith) (by linarith)),
    Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg ha _),← Real.rpow_mul ha,
    show 2*p.toReal/(p.toReal-1)*(p.toReal-1)=2*p.toReal by field_simp [show p.toReal-1≠0 by linarith]]

theorem geomStep_restrict_F (hp : 2<p.toReal) {n l : ℕ} (hl : l≤n) (a d : ℝ)
    (ha : 0≤a) (hd : 0<d) :
    F p (fun _ : Fin l => a) d ≤ F p (geomStep n l a) d := by
  obtain ⟨k,hk⟩ := F_attained p (geomStep n l a) d
  rw [hk,geomStep_cost p hp hl a d ha]
  let j : Fin (l+1) := ⟨min k.val l,Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hh := F_le_cutoff p (fun _ : Fin l=>a) d j
  rw [symmetric_cost_formula p hp a d ha] at hh
  have hsub : (l:ℝ)-(j.val:ℝ)=((l-k.val:ℕ):ℝ) := by
    by_cases h : k.val≤l
    · simp [j,min_eq_left h,Nat.cast_sub h]
    · have h' : l≤k.val := le_of_not_ge h
      simp [j,min_eq_right h',Nat.sub_eq_zero_of_le h']
  rw [hsub] at hh
  refine hh.trans ?_
  have hjk : (j.val:ℝ)≤k.val := by exact_mod_cast (min_le_left k.val l)
  have hhead := div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hjk (by linarith : 0≤p.toReal/2)) (Real.rpow_nonneg hd.le p.toReal)
  have hl' : (l:ℝ)≤n := by exact_mod_cast hl
  linarith

theorem geomStep_F_lower (hp : 2<p.toReal) {n l : ℕ} (hl : l≤n) (a d : ℝ)
    (ha : 0≤a) (hd : 0<d) :
    (l:ℝ)+min ((l:ℝ)^(p.toReal/2)/d^p.toReal)
      ((l:ℝ)^(p.toReal-1)*a^(2*p.toReal)/d^(2*p.toReal)) ≤
      (2:ℝ)^(p.toReal-1)*F p (geomStep n l a) d := by
  exact (symmetric_F_lower p hp a d ha hd (n:=l)).trans
    (mul_le_mul_of_nonneg_left (geomStep_restrict_F p hp hl a d ha hd) (Real.rpow_nonneg (by norm_num) _))

#print axioms geomStep_mass
#print axioms geomStep_restrict_F
#print axioms geomStep_F_lower
end
end RosWeighted
