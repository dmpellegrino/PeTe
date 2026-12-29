import ReductionF
import KernelF
import Concentration65
namespace TypicalBH
open Real Filter Topology Torus Radial MeasureTheory ProbabilityTheory Moments
noncomputable section

def packingF (n : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
    ∃ z : Fin ⌈exp ((1-η)*heightF n m)⌉₊ → T (m*n), ∀ i j, i ≠ j →
      ‖Q (supportF m n) (z i / z j)‖ / (supportF m n).card ≤ 1/log m

theorem sublevelF {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hpck : packingF n)
    {x ε : ℝ} (hx : 0 < x) (hx' : x < 1) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (gaussian (Coeff (supportF m n))).real
      {a | supDisc (supportF m n) (coeffs a) ≤
        x*√(((supportF m n).card:ℝ)*heightF n m)} ≤ ε := by
  let y := (x+1)/2
  have hy : 0 < y := by unfold y; positivity
  have hxy : x < y := by unfold y; linarith
  have h1 : y < 1 := by unfold y; linarith
  let η := (1-y^2)/4
  have hp : 0 < η := by unfold η; nlinarith
  have hs : y^2+η < 1-η := by unfold η; nlinarith
  have hh := heightLimitF hn
  filter_upwards [hpck η hp, threshold64 (C := 1) hxy,hh.eventually (mills64 hy hp),
    hh.eventually (low64 hs he),hh.eventually (eventually_gt_atTop 0)] with m hz ht hq hl hH
  obtain ⟨z,hz⟩ := hz
  let _ : Nonempty (Fin ⌈exp ((1-η)*heightF n m)⌉₊) :=
    Fin.pos_iff_nonempty.mp (Nat.ceil_pos.mpr (exp_pos _))
  have hb := grid64 _ z hH one_pos ht.2.1 ht.2.2 ht.1 hz
  rw [one_pow,one_mul] at hb
  exact hb.trans (hl _ _ (Nat.le_ceil _) (le_trans hq (millsGaussian (by positivity))) measureReal_le_one)

def upperF (n : ℕ) : Prop :=
  ∀ x ε : ℝ, 1 < x → 0 < ε → ∀ᶠ m : ℕ in atTop, (gaussian (Coeff (supportF m n))).real
    {a | x*√(((supportF m n).card:ℝ)*heightF n m) < supDisc (supportF m n) (coeffs a)} ≤ ε

theorem fromGridsF {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hp : packingF n) (hu : upperF n) :
    scaledLimit (d := fun m => m*n) (fun m => supportF m n)
      (fun m => √((m:ℝ)*log m)) (√(2*(n:ℝ)/(n-1))) := by
  apply fromSupF hn
  intro ε he
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  have h1 : 0 < 1-min (ε/2) (1/2) := by linarith [min_le_right (ε/2) (1/2)]
  have h2 : 1-min (ε/2) (1/2) < 1 := sub_lt_self _ (lt_min (by positivity) (by norm_num))
  have hδ := half_pos (half_pos hd)
  filter_upwards [sublevelF hn hp h1 h2 hδ,hu (1+ε/2) _ (by linarith) hδ,
    (heightLimitF hn).eventually (eventually_gt_atTop 0)] with m hl hh ht
  have hN : 0 < ((supportF m n).card:ℝ) := by rw [← Fintype.card_coe]; positivity
  have hb := concentration65 (f := fun a => supDisc (supportF m n) (coeffs a))
    (by positivity) he hl hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt ((measureReal_mono ?_ (measure_ne_top _ _)).trans hb) (half_lt_self hd)
  intro a ha
  exact le_of_lt (show ε < |denominatorC (heightF n m) a - 1| from ha)

#print axioms sublevelF
#print axioms fromGridsF
end
end TypicalBH
