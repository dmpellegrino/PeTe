import RosWeightedNearUpperPrescribed
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

theorem large_dist_partition (p : ℝ) (hp : 2 < p) (k : ℕ) (hk : 0 < k)
    (t : ℝ) (ht : 1 ≤ t) :
    ∃ s m : ℕ, 0 < s ∧ 0 < m ∧ k ≤ s*m ∧
      (s:ℝ)^(p/2-1) ≤ t^p ∧
      (s:ℝ)*(m:ℝ)^(p/2) ≤ (2:ℝ)^p*((k:ℝ)+(k:ℝ)^(p/2)/t^p) := by
  let q := p/2
  have hq : 1 < q := by dsimp [q]; linarith
  have hp0 : 0 < p := by linarith
  let u := t^(p/(q-1))
  have hu : 1 ≤ u := Real.one_le_rpow ht (div_nonneg hp0.le (by linarith))
  let s := min k ⌊u⌋₊
  have hf : 0 < ⌊u⌋₊ := by
    have h : 1 ≤ ⌊u⌋₊ := by exact Nat.le_floor (by simpa using hu)
    omega
  have hs : 0 < s := Nat.lt_min.mpr ⟨hk,hf⟩
  have hsk : s ≤ k := min_le_left _ _
  have hsu : (s:ℝ) ≤ u := (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by linarith : 0 ≤ u))
  have hsr : (0:ℝ)<s := by exact_mod_cast hs
  have hkr : (0:ℝ)<k := by exact_mod_cast hk
  let v := (k:ℝ)/(s:ℝ)
  have hv : 1 ≤ v := (le_div_iff₀ hsr).2 (by rw [one_mul]; exact_mod_cast hsk)
  let m := ⌈v⌉₊
  have hm : 0 < m := by
    have hh := (show (1:ℝ) ≤ v from hv).trans (Nat.le_ceil v)
    have : 1 ≤ m := by exact_mod_cast hh
    omega
  have hmr : (m:ℝ) ≤ 2*v := by linarith [Nat.ceil_lt_add_one (show 0 ≤ v by linarith)]
  have hksm : k ≤ s*m := by
    have hh := (div_le_iff₀ hsr).1 (Nat.le_ceil v)
    exact_mod_cast (show (k:ℝ) ≤ (s:ℝ)*(m:ℝ) by simpa [m,mul_comm] using hh)
  have hpow : u^(q-1) = t^p := by
    unfold u
    rw [← Real.rpow_mul (show 0 ≤ t by linarith),show p/(q-1)*(q-1)=p by field_simp [show q-1 ≠ 0 by linarith]]
  refine ⟨s,m,hs,hm,hksm,?_,?_⟩
  · exact (Real.rpow_le_rpow hsr.le hsu (by linarith : 0 ≤ q-1)).trans_eq hpow
  have hdim : (s:ℝ)*(m:ℝ)^q ≤ (2:ℝ)^q*((k:ℝ)^q/(s:ℝ)^(q-1)) := by
    have hh := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg m) hmr (show 0≤q by linarith)) hsr.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by linarith : 0≤v),Real.div_rpow hkr.le hsr.le] at hh
    rw [Real.rpow_sub hsr q 1,Real.rpow_one]
    convert hh using 1
    field_simp [hsr.ne', (Real.rpow_pos_of_pos hsr q).ne']
    <;> ring
  have h2q : (2:ℝ)^q ≤ (2:ℝ)^p := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [q]; linarith)
  by_cases h : k ≤ ⌊u⌋₊
  · have he : s=k := min_eq_left h
    rw [he] at hdim ⊢
    have hratio : (k:ℝ)^q/(k:ℝ)^(q-1)=(k:ℝ) := by
      rw [Real.rpow_sub hkr q 1,Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hkr q).ne',hkr.ne']
    rw [hratio] at hdim
    exact hdim.trans (mul_le_mul h2q (le_add_of_nonneg_right (div_nonneg
      (Real.rpow_nonneg hkr.le _) (Real.rpow_nonneg (by linarith : 0≤t) _))) hkr.le
      (Real.rpow_nonneg (by norm_num) _))
  · have he : s=⌊u⌋₊ := min_eq_right (le_of_lt (lt_of_not_ge h))
    have hfloor : u ≤ 2*(s:ℝ) := by
      have hh := Nat.lt_floor_add_one u
      rw [← he] at hh
      have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have hpow' := Real.rpow_le_rpow (show 0 ≤ u by linarith) hfloor (show 0 ≤ q-1 by linarith)
    rw [hpow,Real.mul_rpow (by norm_num) hsr.le] at hpow'
    have htpos : 0<t^p := Real.rpow_pos_of_pos (by linarith) _
    have hspos : 0<(s:ℝ)^(q-1) := Real.rpow_pos_of_pos hsr _
    have hh : (k:ℝ)^q/(s:ℝ)^(q-1) ≤ (2:ℝ)^(q-1)*((k:ℝ)^q/t^p) := by
      apply (div_le_iff₀ hspos).2
      rw [show (2:ℝ)^(q-1)*((k:ℝ)^q/t^p)*(s:ℝ)^(q-1) =
        ((k:ℝ)^q/t^p)*((2:ℝ)^(q-1)*(s:ℝ)^(q-1)) by ring]
      exact (div_mul_cancel₀ _ htpos.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left hpow' (div_nonneg (Real.rpow_nonneg hkr.le _) htpos.le))
    refine hdim.trans ((mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num) _)).trans ?_)
    rw [← mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    have hh2 : (2:ℝ)^(q+(q-1)) ≤ (2:ℝ)^p :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [q]; linarith)
    exact mul_le_mul hh2 (le_add_of_nonneg_left hkr.le)
      (div_nonneg (Real.rpow_nonneg hkr.le _) htpos.le) (Real.rpow_nonneg (by norm_num) _)

#print axioms large_dist_partition
end
end RosWeighted
