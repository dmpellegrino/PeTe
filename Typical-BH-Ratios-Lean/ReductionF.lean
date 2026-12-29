import SupportF
import ScaleF
import TransferF
namespace TypicalBH
open MeasureTheory Real Filter Topology Torus Radial
noncomputable section
def heightF (n m : ℕ) := ((n:ℝ)-1)/2 * ((m:ℝ)*log m)

theorem heightLimitF {n : ℕ} (hn : 2 ≤ n) : Tendsto (heightF n) atTop atTop := by
  have hp : 0 < ((n:ℝ)-1)/2 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  unfold heightF
  refine Tendsto.const_mul_atTop hp ?_
  apply tendsto_atTop_mono' _ _ h
  filter_upwards [eventually_gt_atTop (1:ℕ)] with m hm
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm.le
  exact le_mul_of_one_le_left (log_nonneg h1) h1

theorem cardLimitF {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun m => (supportF m n).card) atTop atTop := by
  simp only [cardF]
  exact tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < n)

theorem fromSupF {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hv : ∀ ε : ℝ, 0 < ε → Tendsto (fun m =>
      (gaussian (Coeff (supportF m n))).real
        {a | ε < |denominatorC (heightF n m) a - 1|}) atTop (𝓝 0)) :
    scaledLimit (d := fun m => m*n) (fun m => supportF m n)
      (fun m => √((m:ℝ)*log m)) (√(2*(n:ℝ)/(n-1))) := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht := transferF (d := fun m => m*n) (fun m => supportF m n)
    (cardLimitF hn) (heightF n) hv
  simp only [cardF] at ht
  have hl : ∀ᶠ m : ℕ in atTop, 0 < (m:ℝ)*log m := by
    filter_upwards [eventually_gt_atTop 1] with m hm
    exact mul_pos (by positivity) (log_pos (by exact_mod_cast hm))
  rw [← constF hn]
  refine scaleByRoot (H := heightF n) (L := fun m => (m:ℝ)*log m) ht (scaleF hn)
    ?_ (by positivity) (by linarith) hl
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hl] with m hm
  exact (mul_div_cancel_right₀ _ hm.ne').symm
#print axioms heightLimitF
#print axioms cardLimitF
#print axioms fromSupF
end
end TypicalBH
