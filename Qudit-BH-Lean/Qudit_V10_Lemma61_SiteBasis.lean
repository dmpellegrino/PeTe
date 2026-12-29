/- Lemma 6.1 for different Hermitian orthonormal bases at different sites. -/
import Qudit_V10_Lemma61_TraceBasis
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditLemma61.SiteBasis
noncomputable section
open Classical QuditLemma61 QuditLemma61.Stage2 QuditLemma61.Stage3 QuditLemma61.Final
open QuditGlobalMatrixNorm
local notation "ℓ²(" I ")" => lp (fun _ : I => ℂ) 2
variable {A κ ν L I : Type*} [Fintype κ] [Nonempty κ] [Fintype A] [Fintype ν] [Fintype L]
set_option maxHeartbeats 1000000

theorem model_factorized_site
    (W : ν → ℓ²(κ×κ) ≃ₗᵢ[ℂ] ℓ²(Option A))
    (U : ℓ²(ν→κ×κ) ≃ₗᵢ[ℂ] ℓ²(ν→Option A))
    (hU : ∀ x : ν→κ×κ, ∀ y : ν→Option A,
      ⟪e y,U (e x)⟫_ℂ = ∏ j, ⟪e (y j),W j (e (x j))⟫_ℂ)
    (T : ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ)) (Ts : ν→ℓ²(κ) →L[ℂ] ℓ²(κ))
    (hT : ∀ x y, ⟪e x,T (e y)⟫_ℂ = ∏ v, ⟪e (x v),Ts v (e (y v))⟫_ℂ) :
    Factorized (globalHSWordAmp (G:=Option (Word A)) U T)
      (fun v => localHSWordAmp (W v) (Ts v)) := by
  have h1 := globalAmp_factorized (G:=κ) T Ts hT
  have h2 := QuditPiConj.piIso_conj_factorized U W (globalAmp (G:=κ) T)
    (fun v => localAmp (G:=κ) (Ts v))
    (fun x y => by simpa only [inner_e] using hU y x) h1
  exact globalAmp_factorized _ _ h2

theorem first_estimate_site (t : Finset I) (a : I → ℂ) (S : I→ν→Option A)
    (block : ν→L) (W : ν → ℓ²(κ×κ) ≃ₗᵢ[ℂ] ℓ²(Option A))
    (Hs : ν → A → ℓ²(κ) →L[ℂ] ℓ²(κ))
    (h0 : ∀ v, W v (rowMatrixHS (1 : ℓ²(κ) →L[ℂ] ℓ²(κ))) = e none)
    (hB : ∀ v b, W v (rowMatrixHS (Hs v b)) = e (some b))
    (hH : ∀ v b, (Hs v b).adjoint = Hs v b)
    (T : I→ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ i ∈ t, ∀ x y,
      ⟪e x,T i (e y)⟫_ℂ = ∏ v, ⟪e (x v),siteMatrix (Hs v) (S i v) (e (y v))⟫_ℂ)
    (hblocks : ∀ i ∈ t, ∀ j : L, OneInBlock (fiber block j) (S i)) :
    ‖polynomial t a S‖ ≤ 2 ^ Fintype.card L * ‖∑ i ∈ t, a i • T i‖ := by
  obtain ⟨U,hU⟩ := QuditPiIso.piIso_exists (κ×κ) (Option A) ν W
  have h := global_compression_bound t a S block (fun i => globalHSWordAmp U (T i))
    (fun i v => localHSWordAmp (W v) (siteMatrix (Hs v) (S i v)))
    (fun i hi => model_factorized_site W U hU (T i) (fun v => siteMatrix (Hs v) (S i v)) (hT i hi))
    (fun i _ v => model_siteRealizes (W v) (Hs v) (h0 v) (hB v) (hH v) (S i v)) hblocks
  rw [globalHSWordAmp_polynomial_norm] at h
  exact h

theorem lemma61_site_card (t : Finset I) (a : I → ℂ) (S : I→ν→Option A)
    (block : ν→L) (X : ν → Option A → ℓ²(κ) →L[ℂ] ℓ²(κ))
    (hX0 : ∀ v, X v none = 1)
    (horth : ∀ v i j, QuditLocalHS.normalizedTrace ((X v i)† ∘L X v j) = if i=j then 1 else 0)
    (hcard : Fintype.card (Option A) = Fintype.card κ * Fintype.card κ)
    (hXsa : ∀ v i, (X v i)† = X v i)
    (T : I→ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ i ∈ t, ∀ x y,
      ⟪e x,T i (e y)⟫_ℂ = ∏ v, ⟪e (x v),X v (S i v) (e (y v))⟫_ℂ)
    (hblocks : ∀ i ∈ t, ∀ j : L, OneInBlock (fiber block j) (S i)) :
    ‖polynomial t a S‖ ≤ 2 ^ Fintype.card L * ‖∑ i ∈ t, a i • T i‖ ∧
    ∀ ε : ν→Bool, ‖∑ v, signValue ε v • projection t a S v‖ ≤
      Fintype.card L * ‖polynomial t a S‖ := by
  let B := fun v => QuditLocalHS.matrixBasisIso (X v) (horth v)
    (QuditLocalHS.rowMatrixHS_span_of_card (X v) (horth v) hcard)
  have hB (v : ν) (i : Option A) : B v (e i) = rowMatrixHS (X v i) :=
    QuditLocalHS.matrixBasisIso_e (X v) (horth v) _ i
  let W := fun v => (B v).symm
  have hW (v : ν) (i : Option A) : W v (rowMatrixHS (X v i)) = e i := by
    rw [← hB v i]
    exact (B v).symm_apply_apply _
  have hSite (v : ν) (s : Option A) : siteMatrix (fun b => X v (some b)) s = X v s := by
    cases s with
    | none => exact (hX0 v).symm
    | some b => rfl
  have hW0 (v : ν) : W v (rowMatrixHS (1 : ℓ²(κ) →L[ℂ] ℓ²(κ))) = e none := by
    rw [← hX0 v]
    exact hW v none
  refine ⟨?_,fun ε => second_estimate_fiber t a S block ε hblocks⟩
  apply first_estimate_site t a S block W (fun v b => X v (some b)) hW0
    (fun v b => hW v (some b)) (fun v b => hXsa v (some b)) T
  · intro i hi x y
    simpa only [hSite] using hT i hi x y
  · exact hblocks

#print axioms lemma61_site_card
end
end QuditLemma61.SiteBasis
