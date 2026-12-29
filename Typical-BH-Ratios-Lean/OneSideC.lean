import Lemma62
import NumeratorC
namespace TypicalBH
open MeasureTheory Real Filter Topology Torus Radial

theorem heightDiverges {d : ℕ → ℕ} (hd : ∀ᶠ m in atTop, 2 ≤ d m) :
    Tendsto (fun m => height m (d m)) atTop atTop := by
  have h : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ?_ (h.atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards [hd, eventually_ge_atTop 2] with m hn hm
  have h2 : (2:ℝ) ≤ d m := by exact_mod_cast hn
  have hp : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  exact le_trans (by nlinarith) (heightGrowth hm hn).1

theorem upperSupLimit {d : ℕ → ℕ} (hd : ∀ᶠ m in atTop, 2 ≤ d m) {x : ℝ} (hx : 1 < x) :
    Tendsto (fun m => (gaussian (Coeff (full m (d m)))).real
      {a | x*√(((full m (d m)).card:ℝ)*height m (d m)) < supDisc (full m (d m)) (coeffs a)})
      atTop (𝓝 0) := by
  let ε := (x^2-1)/2
  have he : 0 < ε := by unfold ε; nlinarith
  have hp : 0 < x^2-1-ε := by unfold ε; nlinarith
  have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((heightDiverges hd).const_mul_atTop hp))
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [hd,lemma62tail hx he] with m hn h
  simpa only [Function.comp_apply, neg_mul] using h (d m) hn

theorem lowerSideC (d : ℕ → ℕ) [∀ m, NeZero (d m)]
    (hd : ∀ᶠ m in atTop, 2 ≤ d m) {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    Tendsto (fun m => (uniformSphere (volume : Measure (Coeff (full m (d m))))).real
      {a | √(height m (d m)) / (Nat.choose (m+d m-1) m:ℝ)^(1/(2*(m:ℝ))) *
        sphereRatio m a < y}) atTop (𝓝 0) := by
  let ε := (1-y)/2
  have he : 0 < ε := by unfold ε; linarith
  have hx : 1 < (1-ε)/y := (lt_div_iff₀ hy).mpr (by unfold ε; linarith)
  have ht := (numeratorLimitC d hd ε he).add (upperSupLimit hd hx)
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop 0, (heightDiverges hd).eventually (eventually_gt_atTop 0)]
    with m hm hH
  let Λ := full m (d m)
  have hn : 0 < (Λ.card:ℝ) := by rw [← Fintype.card_coe]; positivity
  have h := transferC (Λ := full m (d m)) hm (height m (d m)) (Set.Iio y) measurableSet_Iio
  rw [full_card _ _ (NeZero.pos _)] at h
  refine h.le.trans (le_trans ?_ (measureReal_union_le _ _))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [gaussian_nonzero (Λ := Λ)] with a ha
  intro hb
  by_cases hu : ε < |numeratorC m a-1|
  · exact Or.inl hu
  right
  have hpos : 0 < supDisc Λ (coeffs a) := by
    have ht' := (parsevalDisc Λ (coeffs a)).2
    change √(energy (coeffs a)) ≤ _ at ht'
    rw [coeff_energy, sqrt_sq (norm_nonneg _)] at ht'
    exact (norm_pos_iff.mpr ha).trans_le ht'
  have hp : 0 < √((Λ.card:ℝ)*height m (d m)) := by positivity
  have hden : 0 < denominatorC (height m (d m)) a := div_pos hpos hp
  have hb' := (div_lt_iff₀ hden).mp (show numeratorC m a / denominatorC (height m (d m)) a < y from hb)
  have hh := (abs_le.mp (not_lt.mp hu)).1
  have hq : (1-ε)/y < denominatorC (height m (d m)) a :=
    (div_lt_iff₀ hy).mpr (by linarith)
  exact (lt_div_iff₀ hp).mp hq
#print axioms heightDiverges
#print axioms upperSupLimit
#print axioms lowerSideC
end TypicalBH

