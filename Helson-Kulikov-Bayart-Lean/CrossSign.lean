import CubicCut

noncomputable section
namespace Helson
open Set

def TailOrder (q : ℝ) (d : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioc (0:ℝ) 1, ∀ y ∈ Ioc (0:ℝ) 1, x ≤ y → 0 < d y → d y / y^q ≤ d x / x^q

variable {q : ℝ} {d : ℝ → ℝ}

theorem cross_at (ho : TailOrder q d) (hne : ∃ x ∈ Ioc (0:ℝ) 1, 0 < d x) :
    ∃ b ∈ Ioc (0:ℝ) 1, (∀ x ∈ Ioo (0:ℝ) b, 0 < d x) ∧
      ∀ x ∈ Ioc b 1, d x ≤ 0 := by
  let s := {x | x ∈ Ioc (0:ℝ) 1 ∧ 0 < d x}
  obtain ⟨u,hu,hd⟩ := hne
  have hne' : s.Nonempty := ⟨u,hu,hd⟩
  have hs : ∀ a ∈ s, a ≤ 1 := fun _ h => h.1.2
  have hbd : BddAbove s := ⟨1,hs⟩
  have hb := hu.1.trans_le (le_csSup hbd (show u ∈ s from ⟨hu,hd⟩))
  have hb' := csSup_le hne' hs
  refine ⟨sSup s, ⟨hb,hb'⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup hne' hx.2
    have h := ho x ⟨hx.1,hx.2.le.trans hb'⟩ y hy.1 hxy.le hy.2
    have hp := (div_pos hy.2 (Real.rpow_pos_of_pos hy.1.1 q)).trans_le h
    simpa only [zero_mul] using (lt_div_iff₀ (Real.rpow_pos_of_pos hx.1 q)).mp hp
  · intro x hx
    apply le_of_not_gt
    intro h
    exact not_le_of_gt hx.1 (le_csSup hbd (show x ∈ s from ⟨⟨hb.trans hx.1,hx.2⟩,h⟩))

theorem tangent_cross {c b x : ℝ} (ho : TailOrder q d)
    (hc : c ∈ Ioo (0:ℝ) b) (hb : b ≤ 1) (hd : ∀ x ∈ Ioo (0:ℝ) b, 0 < d x)
    (hx : x ∈ Ioc (0:ℝ) b) :
    (Real.log c - Real.log x) * (d c / c^q) * x^q ≤
      (Real.log c - Real.log x) * d x := by
  have hC : c ∈ Ioc (0:ℝ) 1 := ⟨hc.1, hc.2.le.trans hb⟩
  have hX : x ∈ Ioc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hb⟩
  have hxp := Real.rpow_pos_of_pos hx.1 q
  rw [mul_assoc]
  rcases le_total x c with hl|hl
  · exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hxp).mp (ho x hX c hC hl (hd c hc)))
      (sub_nonneg.mpr (Real.log_le_log hx.1 hl))
  · apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr (Real.log_le_log hc.1 hl))
    rcases le_or_gt (d x) 0 with hn|hn
    · exact hn.trans (mul_nonneg (div_pos (hd c hc) (Real.rpow_pos_of_pos hc.1 q)).le hxp.le)
    exact (div_le_iff₀ hxp).mp (ho c hC x hX hl hn)

#print axioms cross_at
#print axioms tangent_cross
end Helson
