import RosParam
import RosLog
import RosTail
import RosUniform
open RosParam RosExist Finset
namespace RosChoice
noncomputable def cutoff (q : ℝ) := max (Real.exp 2) (4*(q+2))
noncomputable def height (q : ℝ) (d a r : ℕ) := ⌈coef q d r * a⌉₊

theorem estimate {q : ℝ} {m b d a r : ℕ} (hq : 1 < q)
    (hb : 0 < b) (hd : (b:ℝ)^(q-1) ≤ d) (ha : 0 < a) (ham : a ≤ m)
    (hr : cutoff q ≤ r) (hrb : r ≤ b) :
    bound (m*b) (d*m) b a r (height q d a r) ≤ 1/(Real.exp 1 * ((m*b:ℕ):ℝ))^2 := by
  have hd' : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd
  have hd0 : 0 < d := by exact_mod_cast hd'
  have hm := ha.trans_le ham
  have ha' : (0:ℝ) < a := by positivity
  have ham' : (a:ℝ) ≤ m := by exact_mod_cast ham
  obtain ⟨hr1,hr2⟩ := max_le_iff.mp hr
  have hr' := (Real.exp_pos 2).trans_le hr1
  have hr0 : 0 < r := by exact_mod_cast hr'
  have hh : coef q d r * a ≤ height q d a r := Nat.le_ceil _
  have hh' : 0 < height q d a r := by
    apply Nat.ceil_pos.mpr
    unfold coef
    have : 0 < q - 1 := by linarith
    positivity
  obtain ⟨ht,hl⟩ := label_log hq hd' ha' ham' hr1 hr2 hh
  have hu := RosLog.log_bound hq ha' ham' hr1 (show (r:ℝ) ≤ b by exact_mod_cast hrb) hd
    (h := (height q d a r : ℝ)) (by convert hh using 1; unfold coef; ring)
  refine RosTail.tail _ _ b m _ _ _ _ rfl (Nat.mul_pos hm hb) (Nat.mul_pos hd0 hm) ha
    (ham.trans (Nat.le_mul_of_pos_right m hb)) hr0 hh' rfl ht ?_ ?_
  · rw [Nat.cast_mul, mul_comm (12 * (a:ℝ))]
    rw [div_mul_eq_mul_div] at hu
    exact (le_div_iff₀ (by positivity)).mp hu
  · rw [Nat.cast_mul]
    exact hl

open RosBridge RosUniform
theorem lemma21 {q : ℝ} {m b d : ℕ} (hq : 1 < q)
    (hm : 0 < m) (hb : 0 < b) (hd : (b:ℝ)^(q-1) ≤ d) :
    ∃ σ : Fin d → Equiv.Perm (Fin m × Fin b),
    ∀ r : ℕ, 1 ≤ r → r ≤ b → ∀ A : Finset (Fin m × Fin b), 1 ≤ A.card → A.card ≤ m →
      ((univ.filter fun j => r ≤ (blocks σ j ∩ A).card).card : ℝ) ≤
        C q * A.card * ((d:ℝ) / (r:ℝ)^(q+1) + 1 / (r:ℝ)) := by
  let R := (Icc 1 b).filter fun r : ℕ => cutoff q ≤ (r:ℝ)
  let P := Icc 1 m ×ˢ R
  let δ := 1/(Real.exp 1 * ((m*b:ℕ):ℝ))^2
  have hR : R.card ≤ b := (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  have hp : (P.card:ℝ)*δ < 1 := by
    simpa [P,card_product,Nat.card_Icc,δ] using budget hm hb R hR
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero b := ⟨hb.ne'⟩
  have hbad : ∀ t ∈ P, bound (Fintype.card (Fin m × Fin b)) (Fintype.card (Fin d × Fin m))
       (Fintype.card (Fin b)) t.1 t.2 (height q d t.1 t.2) ≤ δ := by
    intro t ht
    obtain ⟨ha,hr⟩ := mem_product.mp ht
    obtain ⟨hrb,hrc⟩ := mem_filter.mp hr
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact estimate hq hb hd (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 hrc (mem_Icc.mp hrb).2
  obtain ⟨σ,H⟩ := partitions (I:=Fin d) (J:=Fin m) (K:=Fin b) P (height q d) δ hp hbad
  refine ⟨σ, ?_⟩
  intro r hr hrb A ha ham
  rw [mul_right_comm]
  simp only [hits]
  change ((rich σ A r).card : ℝ) ≤ _
  have hd' : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  by_cases h : cutoff q ≤ (r:ℝ)
  · have ht := H A r (mem_product.mpr ⟨mem_Icc.mpr ⟨ha,ham⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,hrb⟩,h⟩⟩)
    have hu := Nat.lt_ceil.mp ht
    exact hu.le.trans (mul_le_mul_of_nonneg_right (large hq hd' hr') (Nat.cast_nonneg _))
  · have hs := RosParam.small σ A hr
    rw [Fintype.card_fin] at hs
    exact (show ((rich σ A r).card : ℝ) ≤ (d:ℝ)*A.card by exact_mod_cast hs).trans
      (mul_le_mul_of_nonneg_right (RosUniform.small hq hd' hr' (lt_of_not_ge h)) (Nat.cast_nonneg _))
#print axioms lemma21
end RosChoice
