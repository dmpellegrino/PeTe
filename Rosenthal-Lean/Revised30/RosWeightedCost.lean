import RosWeightedMaster
import RosWeightedFlat
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

theorem head_cost {p C D N k : ℝ} (hp : 2 < p) (hC : 0 ≤ C)
    (hD : 1 ≤ D) (hN : 1 ≤ N) (hk : 0 ≤ k)
    (hk' : k ≤ 2*C*D^2*N^(2/p)+1) :
    k^(p/2)/D^p ≤ (2*C+1)^(p/2)*N := by
  have hp0 : 0 < p := by linarith
  have hD0 : 0 < D := by linarith
  have hN0 : 0 < N := by linarith
  have hr : 0 ≤ 2/p := by positivity
  have hbase : 1 ≤ D^2*N^(2/p) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) (Real.one_le_rpow hN hr)
  have hkk : k ≤ (2*C+1)*D^2*N^(2/p) := by
    calc
      k ≤ 2*C*D^2*N^(2/p)+1 := hk'
      _ ≤ 2*C*D^2*N^(2/p)+(D^2*N^(2/p)) := add_le_add_left hbase _
      _ = _ := by ring
  have he := Real.rpow_le_rpow hk hkk (show 0 ≤ p/2 by linarith)
  rw [Real.mul_rpow (by positivity : 0 ≤ (2*C+1)*D^2) (Real.rpow_nonneg hN0.le _),
    Real.mul_rpow (by positivity : 0 ≤ 2*C+1) (sq_nonneg D),
    ← Real.rpow_natCast_mul hD0.le, ← Real.rpow_mul hN0.le] at he
  norm_num at he
  rw [div_self hp0.ne', Real.rpow_one] at he
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hD0 _)).2
  convert he using 1 <;> ring

variable {n N : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The tail estimate at a cutoff whose size absorbs the flat part. -/
theorem tail_cost (hp : 2 < p.toReal) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : Antitone w)
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C)
    (k : Fin n) (hk : 2*C*D^2*(N:ℝ)^(2/p.toReal) ≤ k.val)
    (hmaster : ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) →
      ∀ H : ℝ, 0 ≤ H → (∀ i, w i^2*z i ≤ H) →
      ∑ i, w i^2*z i ≤ C*D^2*((N:ℝ)^(1/p.toReal)*(∑ i, z i^p.toReal)^(1/p.toReal)
        +(N:ℝ)^(2/p.toReal)*H)) :
    (tail p.toReal w k)^(p.toReal-1)/D^(2*p.toReal) ≤ (2*C)^p.toReal*N := by
  have hp0 : 0 < p.toReal := by linarith
  have hp1 : 0 < p.toReal-1 := by linarith
  have hexp : 0 < 2*p.toReal/(p.toReal-1) := by positivity
  have ht : 0 ≤ tail p.toReal w k := by
    unfold tail
    apply sum_nonneg
    intro i _
    split
    · exact Real.rpow_nonneg (hw i) _
    · exact le_rfl
  by_cases hk0 : w k = 0
  · have htail : tail p.toReal w k = 0 := by
      unfold tail
      apply sum_eq_zero
      intro i _
      split
      · rename_i hi
        have hwi : w i = 0 := le_antisymm ((hm hi).trans_eq hk0) (hw i)
        rw [hwi, Real.zero_rpow hexp.ne']
      · rfl
    rw [htail, Real.zero_rpow hp1.ne', zero_div]
    positivity
  have hwk : 0 < w k := lt_of_le_of_ne (hw k) (Ne.symm hk0)
  obtain ⟨z,hz,hzb,hL,hZL⟩ := flat_vector hp w hw hm k hwk
  let b := w k^(2*p.toReal/(p.toReal-1))
  let L := ∑ i, w i^2*z i
  let Z := (∑ i, z i^p.toReal)^(1/p.toReal)
  let A := C*D^2*(N:ℝ)^(1/p.toReal)
  have hb : 0 ≤ b := Real.rpow_nonneg (hw k) _
  have hL0 : 0 ≤ L := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hz i)
  have hsum : 0 ≤ ∑ i, z i^p.toReal := sum_nonneg fun i _ => Real.rpow_nonneg (hz i) _
  have hZ : 0 ≤ Z := Real.rpow_nonneg hsum _
  have hA : 0 ≤ A := by unfold A; positivity
  have hZpow : Z^p.toReal ≤ L := by
    unfold Z
    rw [← Real.rpow_mul hsum, show 1/p.toReal*p.toReal = 1 by field_simp, Real.rpow_one]
    exact hZL
  have hmain := hmaster z hz b hb hzb
  change L ≤ C*D^2*((N:ℝ)^(1/p.toReal)*Z+(N:ℝ)^(2/p.toReal)*b) at hmain
  have hcut : C*D^2*(N:ℝ)^(2/p.toReal)*b ≤ L/2 := by
    have hh := mul_le_mul_of_nonneg_right hk hb
    change L = (k.val : ℝ)*b + tail p.toReal w k at hL
    nlinarith
  have hh : L ≤ A*Z+L/2 := by
    unfold A
    rw [mul_add] at hmain
    nlinarith
  have ha := cutoff_absorb hp hL0 hZ hA hZpow hh
  have htL : tail p.toReal w k ≤ L := by
    change L = (k.val : ℝ)*b + tail p.toReal w k at hL
    linarith [mul_nonneg (Nat.cast_nonneg k.val : (0:ℝ) ≤ k.val) hb]
  have hh' := (Real.rpow_le_rpow ht htL hp1.le).trans ha
  unfold A at hh'
  rw [show 2*(C*D^2*(N:ℝ)^(1/p.toReal)) = (2*C)*D^2*(N:ℝ)^(1/p.toReal) by ring,
    Real.mul_rpow (by positivity : 0 ≤ (2*C)*D^2) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.mul_rpow (by positivity : 0 ≤ 2*C) (sq_nonneg D),
    ← Real.rpow_natCast_mul hD.le, ← Real.rpow_mul (Nat.cast_nonneg N : (0:ℝ) ≤ N)] at hh'
  norm_num at hh'
  rw [inv_mul_cancel₀ hp0.ne', Real.rpow_one] at hh'
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hD _)).2
  convert hh' using 1 <;> ring

#print axioms head_cost
#print axioms tail_cost
end
end RosWeighted
