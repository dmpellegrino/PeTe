/- Concrete vacuum-to-incidence and criterion bridge in Section 7. -/
import Qudit_V10_WeightedFinal
import Qudit_V10_Lemma62_Vacuum

open scoped BigOperators InnerProductSpace
namespace QuditWeightedConcrete
open Classical QuditBlockTrace QuditVacuum62 QuditWeightedFinal
open QuditTraceBridge QuditLemma61
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable {ν : Type*} [Fintype ν] {m r : ℕ}
local notation "W" => BW ν m r

def wordSupport (blk : ν → Fin r) (w : W) : Finset ν :=
    Finset.univ.filter (fun v => support blk v w)

theorem support_iff_site (blk : ν → Fin r) (w : W) (v : ν) :
    support blk v w ↔ (atPos r w (blk v)).1 = v := by
  unfold support siteLetter
  split <;> simp_all

theorem support_eq_image (blk : ν → Fin r) (w : W) (hw : Valid blk w) :
    wordSupport blk w = Finset.univ.image (fun i : Fin r => (atPos r w i).1) := by
  ext v
  simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  rw [support_iff_site]
  constructor
  · intro h
    exact ⟨blk v,h⟩
  · rintro ⟨i,hi⟩
    have he : blk v = i := by rw [← hi]; exact hw i
    rwa [he]

theorem support_card (blk : ν → Fin r) (w : W) (hw : Valid blk w) :
    (wordSupport blk w).card = r := by
  rw [support_eq_image blk w hw]
  have hi : Function.Injective (fun i : Fin r => (atPos r w i).1) := by
    intro i j h
    change (atPos r w i).1 = (atPos r w j).1 at h
    simpa only [hw i,hw j] using congrArg blk h
  rw [Finset.card_image_of_injective _ hi]
  simp

theorem support_card_nonzero (blk : ν → Fin r) (f : W → ℝ) (w : W)
    (h : |pad blk f w| ≠ 0) : (wordSupport blk w).card = r := by
  apply support_card
  by_contra hno
  exact h (by simp [pad,hno])

/-- Actual Hilbert-space energy of the site projection equals the
    finite incidence energy of its coefficient array. -/
theorem projected_energy (blk : ν → Fin r) (f : W → ℝ) (i : ν) :
    ‖P blk i f (e vacuum)‖^2 = siteEnergy (wordSupport blk) (fun w => |pad blk f w|) i := by
  rw [← τ_star_mul, P, padded_trace_orthonormal (A := Op ν m) τ blk (S blk) _
    (fun w hw => S_selfadjoint blk w) (fun i j _ _ => vacuumTrace_two blk i j)]
  simp only [pad_masked]
  unfold siteEnergy
  apply Finset.sum_congr rfl
  intro w hw
  by_cases h : support blk i w <;> simp [wordSupport,masked,h,sq_abs]

def coeffProj (blk : ν → Fin r) (f : W → ℝ) (i : ν) : W → ℝ :=
    masked (pad blk f) (support blk) i

theorem coeffProj_pad (blk : ν → Fin r) (f : W → ℝ) (i : ν) (w : W) :
    pad blk (coeffProj blk f i) w = coeffProj blk f i w :=
  pad_masked blk f i w

theorem F_coeffProj (blk : ν → Fin r) (f : W → ℝ) (i : ν) :
    F blk (coeffProj blk f i) = P blk i f := by
  unfold F P
  congr 1
  exact funext (coeffProj_pad blk f i)

theorem pair_projected_energy (blk : ν → Fin r) (f : W → ℝ) (i v : ν) :
    ‖P blk v (coeffProj blk f i) (e vacuum)‖^2 =
      pairEnergy (wordSupport blk) (fun w => |pad blk f w|) i v := by
  rw [projected_energy]
  unfold siteEnergy pairEnergy
  apply Finset.sum_congr rfl
  intro w hw
  simp only [coeffProj_pad]
  by_cases hi : support blk i w <;> by_cases hv : support blk v w <;>
    simp [wordSupport,coeffProj,masked,hi,hv,sq_abs]

theorem actual_incidence_fixed (blk : ν → Fin r) (f : W → ℝ) (i : ν) :
    (∑ v : ν, ‖P blk v (coeffProj blk f i) (e vacuum)‖^2) =
      r * ‖P blk i f (e vacuum)‖^2 := by
  simp_rw [pair_projected_energy,projected_energy]
  exact incidence_right (wordSupport blk) (fun w => |pad blk f w|) r
    (support_card_nonzero blk f) i

theorem actual_incidence_sum (blk : ν → Fin r) (f : W → ℝ) (v : ν) :
    (∑ i : ν, ‖P blk v (coeffProj blk f i) (e vacuum)‖^2) =
      r * ‖P blk v f (e vacuum)‖^2 := by
  simp_rw [pair_projected_energy,projected_energy]
  exact incidence (wordSupport blk) (fun w => |pad blk f w|) r
    (support_card_nonzero blk f) v

/-- Exact Section 7 criterion, now in the actual finite-word Hilbert
    representation certified for Lemma 6.2. No fourth-moment or
    commutator assumptions remain. -/
theorem actual_criterion (blk : ν → Fin r) (f : W → ℝ)
    (h : ∀ i, ‖P blk i f (e vacuum)‖^2 ≤ 1) (i : ν) :
    ‖(P blk i f * P blk i f) (e vacuum)‖ +
      Real.sqrt (∑ j : ν, ‖QuditTraceBridge.commutator (P blk i f) (P blk j f) (e vacuum)‖^2) ≤
      L r * ‖P blk i f (e vacuum)‖ := by
  let b := fun w : W => |pad blk f w|
  let q := fun v : ν => ‖(P blk v f * P blk v f) (e vacuum)‖
  let c := fun u v : ν => ‖QuditTraceBridge.commutator (P blk u f) (P blk v f) (e vacuum)‖^2
  have hb : admissible (wordSupport blk) b := ⟨fun w => abs_nonneg _, fun v => by
    dsimp [b]
    rw [← projected_energy]
    exact h v⟩
  have hq (v : ν) : q v ^ 2 ≤ (3 : ℝ)^r * siteEnergy (wordSupport blk) b v ^ 2 := by
    dsimp [q,b]
    rw [← projected_energy]
    have hq' := concrete_fourth_norm_estimate blk (coeffProj blk f v)
    rw [F_coeffProj] at hq'
    convert hq' using 1
    ring
  have hc (u v : ν) : c u v ≤ 2 * (3 : ℝ)^r * ∑ w : ν,
      pairEnergy (wordSupport blk) b u w * pairEnergy (wordSupport blk) b v w := by
    dsimp [c,b]
    simp_rw [← pair_projected_energy]
    have hc' := concrete_commutator_norm_estimate blk (coeffProj blk f u) (coeffProj blk f v)
    simpa only [F_coeffProj] using hc'
  have hc' := criterion (wordSupport blk) b r (support_card_nonzero blk f) hb q c hq hc i
  dsimp [q,c,b] at hc'
  rw [← projected_energy, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hc'
  exact hc'

#print axioms support_card
#print axioms projected_energy
#print axioms pair_projected_energy
#print axioms actual_incidence_fixed
#print axioms actual_incidence_sum
#print axioms actual_criterion
end
end QuditWeightedConcrete
