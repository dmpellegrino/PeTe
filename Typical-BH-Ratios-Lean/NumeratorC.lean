import PowerC
import TransferC
namespace TypicalBH
open Filter Topology MeasureTheory Real Radial
lemma shrinkC {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    |x^s-1| ≤ |x-1| := by
  rcases le_total x 1 with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (rpow_le_one hx h hs)), abs_of_nonpos (sub_nonpos.mpr h)]
    have ht := rpow_le_rpow_of_exponent_ge' hx h hs hs1
    rw [rpow_one] at ht
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (one_le_rpow h hs)),abs_of_nonneg (sub_nonneg.mpr h)]
    have ht := rpow_le_rpow_of_exponent_le h hs1
    rw [rpow_one] at ht
    linarith

theorem numeratorBoundC {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ m in atTop, ∀ {n : ℕ} (Λ : Finset (Fin n → ℕ))
      [Nonempty ↥Λ], (gaussian (Coeff Λ)).real {a | ε < |numeratorC m a - 1|} ≤ 2*r^Λ.card := by
  let δ := min ε (1/2)
  have hd : 0 < δ := lt_min he (by norm_num)
  have hl : 0 < 1-δ := by linarith [show δ ≤ 1/2 from min_le_right _ _]
  obtain ⟨r,hr,hr1,hrb⟩ := powerBoundC hl (by linarith)
  obtain ⟨s,hs,hs1,hsb⟩ := powerBoundC (show 0 < 1+δ by positivity) (by linarith)
  refine ⟨max r s,lt_max_of_lt_left hr,max_lt hr1 hs1,?_⟩
  filter_upwards [hrb,hsb,eventually_ge_atTop 1] with m hu hv hm
  intro n Λ hΛ
  have hn : 0 < (Λ.card:ℝ) := by rw [← Fintype.card_coe]; positivity
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ha : ((m:ℝ)+1)/(2*m) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [two_mul]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add
      ((hu Λ).trans (pow_le_pow_left₀ hr.le (le_max_left _ _) _))
      ((hv Λ).trans (pow_le_pow_left₀ hs.le (le_max_right _ _) _))))
  intro a h
  have hx : 0 ≤ sumC Λ m a := by unfold sumC; positivity
  change ε < |numeratorC m a - 1| at h
  have eq : numeratorC m a = (sumC Λ m a / (Λ.card:ℝ)) ^ (((m:ℝ)+1)/(2*m)) :=
    (Real.div_rpow hx hn.le _).symm
  rw [eq] at h
  have hh := lt_of_le_of_lt (show δ ≤ ε from min_le_left _ _) (h.trans_le
    (shrinkC (div_nonneg hx hn.le) (by positivity) ha))
  rcases lt_abs.mp hh with h1|h2
  · right
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp (by linarith))
      (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
  · left
    exact mul_le_mul_of_nonpos_left ((div_le_iff₀ hn).mp (by linarith))
      (sub_nonpos.mpr ((le_div_iff₀ hl).mpr (by linarith)))
#print axioms shrinkC
#print axioms numeratorBoundC

theorem numeratorLimitC (d : ℕ → ℕ) [∀ m, NeZero (d m)]
    (hd : ∀ᶠ m in atTop, 2 ≤ d m) :
    gaussianLimitC d (fun m => numeratorC m) := by
  intro ε he
  obtain ⟨r,hr,hr1,h⟩ := numeratorBoundC he
  have ht : Tendsto (fun m => (full m (d m)).card) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [hd] with m hm
    rw [full_card m _ (NeZero.pos _)]
    exact (Nat.le_succ m).trans ((Nat.choose_succ_self_right m).symm.le.trans
      (Nat.choose_le_choose m (by omega)))
  have hz := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).comp ht).const_mul 2
  rw [mul_zero] at hz
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hz
  filter_upwards [h] with m hm
  exact hm (full m (d m))

theorem normalizedFromSup (d : ℕ → ℕ) [∀ m, NeZero (d m)]
    (hd : ∀ᶠ m in atTop, 2 ≤ d m)
    (hv : gaussianLimitC d (fun m => denominatorC (height m (d m)))) :
    normalizedFull d := normalizedFromGaussian d (numeratorLimitC d hd) hv
#print axioms numeratorLimitC
#print axioms normalizedFromSup
end TypicalBH

