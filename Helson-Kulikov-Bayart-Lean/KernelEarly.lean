import KernelTail
import RemainderDecay
import KernelConcentration
noncomputable section
namespace Helson.ClockData
open MeasureTheory Real Set
variable {n : ℕ} {p κ : ℝ} (a : ClockData n p)

def early (i : Fin (n+1)) := ∫ t in Ico a.start (a.onset i), a.kernelEnergy i t

theorem early_zero (hw : ∀ i, ‖a.w i‖ < 1) (hr : 1 ≤ a.R)
    (i : Fin (n+1)) (hi : diskK a.w i ≤ a.R) : a.early i = 0 := by
  have hk := diskK_ge hw i
  have h := clock_mono a.H (log_nonneg hk) (log_le_log (zero_lt_one.trans_le hk) hi)
  rw [clock_eq hr] at h
  have e : a.onset i = a.start := max_eq_left h
  simp [early,e]

theorem kernel_reduction (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (hw : ∀ i, ‖a.w i‖ < 1) (hr : 1 ≤ a.R) (hH : 0 ≤ a.H)
    (he : scale (radii a.w) (diskK a.w) (1/a.R) = (log a.R)^4)
    (hb : ∀ i, a.B i = concreteKernel hp (hp.trans_le hk) (hw i)) :
    (∑ i, ∫ t in Ici a.start, a.kernelEnergy i t) ≤
      (∑ i ∈ Finset.univ.filter (fun j => a.R < diskK a.w j), a.early i) +
        24576*exp (-a.H) := by
  have eq (i) : (∫ t in Ici a.start, a.kernelEnergy i t) =
      a.early i + ∫ t in Ici (a.onset i), a.kernelEnergy i t := by
    have ho : a.start ≤ a.onset i := le_max_left _ _
    have hd : Disjoint (Ico a.start (a.onset i)) (Ici (a.onset i)) :=
      Set.disjoint_left.mpr fun _ hx hy => (not_lt.mpr hy) hx.2
    obtain ⟨C,hc,hg⟩ := concrete_gap (κ := κ) hp (hw i) (a.B i)
      (by rw [hb i]; exact concrete_kernel_ae hp (hp.trans_le hk) (hw i))
    have hi := a.kernel_integrable hp i (one_time_integrated hp (a.B i) hc hg a.start).1
    rw [← Ico_union_Ici_eq_Ici ho,setIntegral_union hd measurableSet_Ici
      (hi.mono_set Ico_subset_Ici_self) (hi.mono_set (Ici_subset_Ici.mpr ho))]
    rfl
  simp_rw [eq]
  rw [Finset.sum_add_distrib]
  have e : (∑ i ∈ Finset.univ.filter (fun j => a.R < diskK a.w j), a.early i) =
      ∑ i, a.early i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi h
    exact a.early_zero hw hr i (le_of_not_gt fun h' => h (Finset.mem_filter.mpr ⟨hi,h'⟩))
  rw [e]
  exact add_le_add le_rfl (a.kernel_tail_sum hp hk hu hw hr hH he hb)

#print axioms kernel_reduction
end Helson.ClockData
