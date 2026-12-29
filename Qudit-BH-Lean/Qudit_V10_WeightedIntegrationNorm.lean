/- Weighted support normalization in the concrete word model. -/
import Qudit_V10_WeightedConcrete
import Qudit_V10_Lemma22
import Qudit_V10_ExponentSelection

open scoped BigOperators InnerProductSpace
namespace QuditWeightedIntegration
open Classical QuditBlockTrace QuditVacuum62 QuditWeightedFinal QuditWeightedConcrete
open QuditTraceBridge QuditLemma61 QuditExponentSelection
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable {ν : Type*} [Fintype ν] {m r : ℕ}
local notation "W" => BW ν m r
local notation "G" => Supports ν r

def groupEnergy (blk : ν → Fin r) (f : W → ℝ) (s : G) : ℝ :=
    ∑ w, if wordSupport blk w = s.val then (pad blk f w)^2 else 0

def groupNorm (blk : ν → Fin r) (f : W → ℝ) (s : G) : ℝ :=
    Real.sqrt (groupEnergy blk f s)

theorem groupEnergy_nonneg (blk : ν → Fin r) (f : W → ℝ) (s : G) :
    0 ≤ groupEnergy blk f s := by
  apply Finset.sum_nonneg
  intro w _
  split <;> positivity

theorem groupNorm_sq (blk : ν → Fin r) (f : W → ℝ) (s : G) :
    (groupNorm blk f s)^2 = groupEnergy blk f s :=
  Real.sq_sqrt (groupEnergy_nonneg blk f s)

theorem word_le_group (blk : ν → Fin r) (f : W → ℝ) (s : G) (w : W)
    (he : wordSupport blk w = s.val) :
    (pad blk f w)^2 ≤ groupEnergy blk f s := by
  unfold groupEnergy
  simpa only [he, if_true] using (Finset.single_le_sum
    (f:= fun z : W => if wordSupport blk z = s.val then (pad blk f z)^2 else 0)
    (fun z _ => by dsimp; split <;> positivity) (Finset.mem_univ w))

def scaleWeight (blk : ν → Fin r) (lam : ν → ℝ) (w : W) : ℝ :=
    ∑ v ∈ wordSupport blk w, lam v

def normalize (blk : ν → Fin r) (f : W → ℝ) (lam : ν → ℝ) (w : W) : ℝ :=
    pad blk f w / scaleWeight blk lam w

@[simp] theorem pad_normalize (blk : ν → Fin r) (f : W → ℝ) (lam : ν → ℝ) (w : W) :
    pad blk (normalize blk f lam) w = normalize blk f lam w := by
  by_cases hv : Valid blk w <;> simp [normalize,pad,hv]

theorem scale_eq (blk : ν → Fin r) (lam : ν → ℝ) (w : W) (s : G)
    (he : wordSupport blk w = s.val) :
    scaleWeight blk lam w = QuditWeights.l (fun t : G => t.val) lam s := by
  simp only [scaleWeight,QuditWeights.l,he]

theorem normalize_group (blk : ν → Fin r) (f : W → ℝ) (lam : ν → ℝ) (x : G → ℝ)
    (hrel : ∀ s, groupNorm blk f s = x s * QuditWeights.l (fun t : G => t.val) lam s)
    (hzero : ∀ s, groupNorm blk f s = 0 → x s = 0) (s : G) :
    groupEnergy blk (normalize blk f lam) s = (x s)^2 := by
  let l := QuditWeights.l (fun t : G => t.val) lam s
  have hsum : groupEnergy blk (normalize blk f lam) s = groupEnergy blk f s / l^2 := by
    unfold groupEnergy
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro w _
    by_cases he : wordSupport blk w = s.val
    · simp only [he,if_true,pad_normalize,normalize,scale_eq blk lam w s he,div_pow]
      rfl
    · simp [he]
  rw [hsum,← groupNorm_sq]
  change (groupNorm blk f s)^2 / l^2 = (x s)^2
  have hr : groupNorm blk f s = x s * l := hrel s
  rw [hr]
  by_cases hl : l = 0
  · have hz : x s = 0 := hzero s (by rw [hr,hl,mul_zero])
    simp [hl,hz]
  · field_simp
    ring

theorem scale_normalize (blk : ν → Fin r) (f : W → ℝ) (lam : ν → ℝ) (x : G → ℝ)
    (hrel : ∀ s, groupNorm blk f s = x s * QuditWeights.l (fun t : G => t.val) lam s)
    (w : W) :
    scaleWeight blk lam w * normalize blk f lam w = pad blk f w := by
  by_cases h : scaleWeight blk lam w = 0
  · have hz : pad blk f w = 0 := by
      by_cases hv : Valid blk w
      · let s : G := ⟨wordSupport blk w,support_card blk w hv⟩
        have hl : QuditWeights.l (fun t : G => t.val) lam s = 0 := by
          rw [← scale_eq blk lam w s rfl,h]
        have hg : groupNorm blk f s = 0 := by rw [hrel,hl,mul_zero]
        have hh := word_le_group blk f s w rfl
        rw [← groupNorm_sq,hg] at hh
        nlinarith
      · exact pad_invalid blk f w hv
    simp [h,hz]
  · unfold normalize
    field_simp

theorem energy_partition (blk : ν → Fin r) (f : W → ℝ) (i : ν) :
    siteEnergy (wordSupport blk) (fun w => |pad blk f w|) i =
      ∑ s : G, if i ∈ s.val then groupEnergy blk f s else 0 := by
  unfold siteEnergy groupEnergy
  have hi : ∀ s : G, (if i ∈ s.val then
      (∑ w : W, if wordSupport blk w = s.val then (pad blk f w)^2 else 0)
      else 0) =
      ∑ w : W, if i ∈ s.val then
        (if wordSupport blk w = s.val then (pad blk f w)^2 else 0) else 0 := by
    intro s
    by_cases hs : i ∈ s.val <;> simp [hs]
  simp_rw [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hv : Valid blk w
  · let s : G := ⟨wordSupport blk w,support_card blk w hv⟩
    rw [Finset.sum_eq_single s]
    · simp [s,sq_abs]
    · intro t _ ht
      have he : wordSupport blk w ≠ t.val := fun h => ht (Subtype.ext h.symm)
      simp [he]
    · simp
  · simp [pad_invalid blk f w hv]

theorem projected_normalized (blk : ν → Fin r) (f : W → ℝ) (lam : ν → ℝ) (x : G → ℝ)
    (hrel : ∀ s, groupNorm blk f s = x s * QuditWeights.l (fun t : G => t.val) lam s)
    (hzero : ∀ s, groupNorm blk f s = 0 → x s = 0) (i : ν) :
    ‖P blk i (normalize blk f lam) (e vacuum)‖^2 =
      siteEnergy (fun t : G => t.val) x i := by
  rw [projected_energy,energy_partition]
  simp only [normalize_group blk f lam x hrel hzero,siteEnergy]

/-- The optimizer of Lemma 2.2 gives the normalized coefficient array
    with the exact incidence constraints and total weighted mass. -/
theorem normalized_exists (blk : ν → Fin r) (f : W → ℝ) (hr : 0<r) :
    ∃ lam : ν → ℝ, (∀ v,0≤lam v) ∧
      (∀ i, ‖P blk i (normalize blk f lam) (e vacuum)‖^2 ≤ 1) ∧
      QuditWeights.W (fun s : G => s.val) (groupNorm blk f) =
        ∑ i, lam i * ‖P blk i (normalize blk f lam) (e vacuum)‖^2 ∧
      (∀ w, scaleWeight blk lam w * normalize blk f lam w = pad blk f w) := by
  obtain ⟨lam,x,rho,hl,hx,hrel,hsat,hW,ho,hzero,_,_⟩ :=
    QuditWeights.lemma22 (fun s : G => s.val) (groupNorm blk f) r hr
      (fun s => s.property) (fun s => Real.sqrt_nonneg _)
  have he := projected_normalized blk f lam x hrel hzero
  refine ⟨lam,hl,?_ ,?_ ,scale_normalize blk f lam x hrel⟩
  · intro i
    rw [he,← QuditWeights.load_eq_siteEnergy]
    exact hx.2 i
  · simp_rw [he,hW]
    symm
    apply saturation (fun s : G => s.val) x lam hl
    intro i h
    rw [← QuditWeights.load_eq_siteEnergy]
    exact hsat i h

theorem weighted_double_projection (blk : ν → Fin r) (f : W → ℝ) (lam : ν → ℝ)
    (hrec : ∀ w, scaleWeight blk lam w * normalize blk f lam w = pad blk f w) (i : ν) :
    (∑ v, lam v • P blk v (coeffProj blk (normalize blk f lam) i)) = P blk i f := by
  simp only [P,series,coeffProj_pad,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [← Finset.sum_smul]
  congr 1
  unfold coeffProj masked
  simp only [pad_normalize]
  have hp : pad blk (fun z => if support blk i z then normalize blk f lam z else 0) w =
      (if support blk i w then normalize blk f lam w else 0) := by
    by_cases hv : Valid blk w
    · simp [pad,hv]
    · simp [pad,hv,normalize]
  simp only [hp]
  by_cases hi : support blk i w
  · simp only [hi,if_true]
    simp_rw [mul_ite,mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    simpa only [scaleWeight,wordSupport] using hrec w
  · simp [hi]

#print axioms normalized_exists
#print axioms weighted_double_projection
end
end QuditWeightedIntegration
