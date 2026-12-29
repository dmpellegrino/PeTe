import NumeratorD
import RadiusD
namespace TypicalBH
open Real Filter Topology MeasureTheory Radial

/-- The project Gaussian has coordinate variance 1/2, hence the factor √2. -/
theorem lemma72 {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun m : ℕ => (gaussian (VecD m n)).real
      {a | ε < |numeratorD (√2 • a) - 1|}) atTop (𝓝 0) := by
  let _ : NeZero n := ⟨by omega⟩
  let δ := min (ε/4) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have ht : Tendsto (fun m : ℕ => 2 / (((full m n).card:ℝ)*δ^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((sizeD hn).atTop_mul_const (by positivity))
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [numeratorControlD hn he] with m hm
  have hr := radiusD (ι := ↥(full m n)) hd
  simp only [Fintype.card_coe] at hr
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hr
  intro a ha
  by_contra hb
  apply (not_lt_of_ge (hm (√2 • a) ?_)) ha
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt (by norm_num)]
  exact le_of_not_gt hb

#print axioms lemma72
end TypicalBH
