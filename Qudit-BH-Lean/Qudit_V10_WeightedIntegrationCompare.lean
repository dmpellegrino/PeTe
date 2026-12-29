/- Connecting the concrete padded word model to the physical norm comparison. -/
import Qudit_V10_WeightedConcrete
import Qudit_V10_Lemma61_TraceBasis
import Qudit_V10_Lemma51_Stage2

open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditWeightedIntegration
open Classical QuditBlockTrace QuditVacuum62 QuditWeightedConcrete
open QuditTraceBridge QuditLemma61 QuditLemma61.Stage2 QuditLemma61.Stage3
noncomputable section
set_option maxHeartbeats 1000000
variable {ν : Type*} [Fintype ν] {m r : ℕ}
local notation "W" => BW ν m r
local notation "ℓ²(" I ")" => lp (fun _ : I => ℂ) 2

theorem support_letterFin (blk : ν → Fin r) (w : W) (v : ν) :
    support blk v w ↔ siteLetterFin blk w v ≠ none := by
  rw [support_iff_site]
  unfold siteLetterFin
  split <;> simp_all

theorem valid_oneInBlock (blk : ν → Fin r) (w : W) (hv : Valid blk w) (j : Fin r) :
    OneInBlock (fiber blk j) (siteLetterFin blk w) := by
  refine ⟨(atPos r w j).1, ?_, ?_, ?_⟩
  · simp [fiber,hv j]
  · rw [← support_letterFin,support_iff_site,hv j]
  · intro v hv' hne
    have hj : blk v = j := by simpa [fiber] using hv'
    unfold siteLetterFin
    simp [hj,Ne.symm hne]

theorem F_polynomial (blk : ν → Fin r) (f : W → ℝ) :
    F blk f = polynomial (Finset.univ.filter (Valid blk)) (fun w => (f w : ℂ))
      (siteLetterFin blk) := by
  unfold F series polynomial
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : Valid blk w
  · simp [pad,h,S]
  · simp [pad,h]

theorem P_projection (blk : ν → Fin r) (f : W → ℝ) (v : ν) :
    P blk v f = projection (Finset.univ.filter (Valid blk)) (fun w => (f w : ℂ))
      (siteLetterFin blk) v := by
  unfold P series projection
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : Valid blk w
  · by_cases hs : support blk v w
    · simp [pad,masked,h,hs,S,(support_letterFin blk w v).mp hs]
    · have hz : siteLetterFin blk w v = none := by
        exact not_ne_iff.mp (fun hh => hs ((support_letterFin blk w v).mpr hh))
      simp [pad,masked,h,hs,hz]
  · simp [pad,masked,h]

theorem signed_projection_bound (blk : ν → Fin r) (f : W → ℝ)
    {κ : Type*} [Fintype κ] [Nonempty κ]
    (X : Option (Fin m) → ℓ²(κ) →L[ℂ] ℓ²(κ)) (hX0 : X none = 1)
    (horth : ∀ i j, QuditLocalHS.normalizedTrace ((X i)† ∘L X j) = if i=j then 1 else 0)
    (hcard : Fintype.card (Option (Fin m)) = Fintype.card κ * Fintype.card κ)
    (hXsa : ∀ i, (X i)† = X i)
    (T : W → ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ w, Valid blk w → ∀ x y,
      ⟪e x,T w (e y)⟫_ℂ = ∏ v, ⟪e (x v),X (siteLetterFin blk w v) (e (y v))⟫_ℂ) :
    ‖F blk f‖ ≤ 2^r * ‖∑ w, ((pad blk f w : ℝ) : ℂ) • T w‖ ∧
    ∀ ε : ν → Bool, ‖∑ v, QuditLemma51Stage2.signR (ε v) • P blk v f‖ ≤
      (r : ℝ) * ‖F blk f‖ := by
  obtain ⟨h1,h2⟩ := QuditLemma61.TraceBasis.lemma61_card
    (Finset.univ.filter (Valid blk)) (fun w => (f w : ℂ)) (siteLetterFin blk) blk
    X hX0 (fun i j => by by_cases h : i=j <;> simpa [h] using horth i j) hcard hXsa T
    (fun w hw => hT w (Finset.mem_filter.mp hw).2)
    (fun w hw => valid_oneInBlock blk w (Finset.mem_filter.mp hw).2)
  rw [← F_polynomial] at h1
  simp only [Fintype.card_fin] at h1 h2
  constructor
  · have he : ∑ w ∈ Finset.univ.filter (Valid blk), (f w : ℂ) • T w =
        ∑ w, ((pad blk f w : ℝ) : ℂ) • T w := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : Valid blk w <;> simp [pad,h]
    rwa [he] at h1
  · intro ε
    have hh := h2 (fun v => !(ε v))
    rw [← F_polynomial] at hh
    have he : ∑ v, signValue (fun v => !(ε v)) v •
          projection (Finset.univ.filter (Valid blk)) (fun w => (f w : ℂ)) (siteLetterFin blk) v =
        ∑ v, QuditLemma51Stage2.signR (ε v) • P blk v f := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← P_projection]
      cases h : ε v <;> simp [signValue,QuditLemma51Stage2.signR,h]
    rwa [he] at hh

#print axioms signed_projection_bound
end
end QuditWeightedIntegration
