/- Complete norm comparison of the word substitution in Lemma 6.1,
   with the local Hermitian Hilbert-Schmidt basis given explicitly. -/
import Qudit_V10_Lemma61_Stage3
import Qudit_V10_Lemma61_PiConj
import Qudit_V10_PiIso
import Qudit_V10_GlobalMatrixNorm

open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditLemma61.Final
noncomputable section
open Classical QuditLemma61 QuditLemma61.Stage2 QuditLemma61.Stage3
open QuditGlobalMatrixNorm
local notation "ℓ²(" I ")" => lp (fun _ : I => ℂ) 2

variable {A κ ν L I : Type*} [Fintype κ] [Nonempty κ] [Fintype A] [Fintype ν] [Fintype L]
set_option maxHeartbeats 1000000

theorem model_factorized
    (W : ℓ²(κ×κ) ≃ₗᵢ[ℂ] ℓ²(Option A)) (U : ℓ²(ν→κ×κ) ≃ₗᵢ[ℂ] ℓ²(ν→Option A))
    (hU : ∀ x : ν→κ×κ, ∀ y : ν→Option A,
      ⟪e y,U (e x)⟫_ℂ = ∏ j, ⟪e (y j),W (e (x j))⟫_ℂ)
    (T : ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ)) (Ts : ν→ℓ²(κ) →L[ℂ] ℓ²(κ))
    (hT : ∀ x y, ⟪e x,T (e y)⟫_ℂ = ∏ v, ⟪e (x v),Ts v (e (y v))⟫_ℂ) :
    Factorized (globalHSWordAmp (G:=Option (Word A)) U T)
      (fun v => localHSWordAmp W (Ts v)) := by
  have h1 := globalAmp_factorized (G:=κ) T Ts hT
  have h2 := QuditPiConj.piIso_conj_factorized U (fun _ => W) (globalAmp (G:=κ) T)
    (fun v => localAmp (G:=κ) (Ts v))
    (fun x y => by simpa only [inner_e] using hU y x) h1
  exact globalAmp_factorized _ _ h2

def siteMatrix (Hs : A → ℓ²(κ) →L[ℂ] ℓ²(κ)) (a : Option A) :
    ℓ²(κ) →L[ℂ] ℓ²(κ) := a.elim 1 Hs

theorem model_siteRealizes
    (W : ℓ²(κ×κ) ≃ₗᵢ[ℂ] ℓ²(Option A))
    (Hs : A → ℓ²(κ) →L[ℂ] ℓ²(κ))
    (h0 : W (rowMatrixHS (1 : ℓ²(κ) →L[ℂ] ℓ²(κ))) = e none)
    (hB : ∀ a : A,W (rowMatrixHS (Hs a)) = e (some a))
    (hH : ∀ a : A,(Hs a).adjoint = Hs a) (s : Option A) :
    SiteRealizes s (localHSWordAmp (G:=Option (Word A)) W (siteMatrix Hs s)) := by
  cases s with
  | none => exact localHSWordAmp_id W
  | some a =>
    refine ⟨localHSWordAmp_selfAdjoint W (Hs a) (hH a),?_⟩
    intro w
    exact localHSWordAmp_e W (Hs a) none (some a) h0 (hB a) (some w)

theorem first_estimate (t : Finset I) (a : I → ℂ) (S : I→ν→Option A)
    (block : ν→L) (W : ℓ²(κ×κ) ≃ₗᵢ[ℂ] ℓ²(Option A))
    (Hs : A → ℓ²(κ) →L[ℂ] ℓ²(κ))
    (h0 : W (rowMatrixHS (1 : ℓ²(κ) →L[ℂ] ℓ²(κ))) = e none)
    (hB : ∀ b : A,W (rowMatrixHS (Hs b)) = e (some b))
    (hH : ∀ b : A,(Hs b).adjoint = Hs b)
    (T : I→ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ i ∈ t, ∀ x y,
      ⟪e x,T i (e y)⟫_ℂ = ∏ v, ⟪e (x v),siteMatrix Hs (S i v) (e (y v))⟫_ℂ)
    (hblocks : ∀ i ∈ t, ∀ j : L, OneInBlock (fiber block j) (S i)) :
    ‖polynomial t a S‖ ≤ 2 ^ Fintype.card L * ‖∑ i ∈ t, a i • T i‖ := by
  obtain ⟨U,hU⟩ := QuditPiIso.piIso_exists (κ×κ) (Option A) ν (fun _ => W)
  have h := global_compression_bound t a S block (fun i => globalHSWordAmp U (T i))
    (fun i v => localHSWordAmp W (siteMatrix Hs (S i v)))
    (fun i hi => model_factorized W U hU (T i) (fun v => siteMatrix Hs (S i v)) (hT i hi))
    (fun i _ v => model_siteRealizes W Hs h0 hB hH (S i v)) hblocks
  rw [globalHSWordAmp_polynomial_norm] at h
  exact h

theorem second_estimate_fiber (t : Finset I) (a : I → ℂ) (S : I→ν→Option A)
    (block : ν→L) (ε : ν→Bool)
    (hblocks : ∀ i∈t, ∀ j : L, OneInBlock (fiber block j) (S i)) :
    ‖∑ v, signValue ε v • projection t a S v‖ ≤ Fintype.card L * ‖polynomial t a S‖ := by
  have hdisj : ((↑(Finset.univ : Finset L)) : Set L).PairwiseDisjoint (fiber block) := by
    intro j hj k hk hne
    apply Finset.disjoint_left.mpr
    intro v hvj hvk
    exact hne (((Finset.mem_filter.mp hvj).2).symm.trans (Finset.mem_filter.mp hvk).2)
  have hcover : (Finset.univ : Finset L).biUnion (fiber block) = Finset.univ := by
    ext v
    simp [fiber]
  simpa only [Finset.card_univ] using
    global_signed_norm t a S Finset.univ (fiber block) ε (fun j _ i hi => hblocks i hi j) hdisj hcover

theorem lemma61 (t : Finset I) (a : I → ℂ) (S : I→ν→Option A)
    (block : ν→L) (W : ℓ²(κ×κ) ≃ₗᵢ[ℂ] ℓ²(Option A))
    (Hs : A → ℓ²(κ) →L[ℂ] ℓ²(κ))
    (h0 : W (rowMatrixHS (1 : ℓ²(κ) →L[ℂ] ℓ²(κ))) = e none)
    (hB : ∀ b : A,W (rowMatrixHS (Hs b)) = e (some b))
    (hH : ∀ b : A,(Hs b).adjoint = Hs b)
    (T : I→ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ i ∈ t, ∀ x y,
      ⟪e x,T i (e y)⟫_ℂ = ∏ v, ⟪e (x v),siteMatrix Hs (S i v) (e (y v))⟫_ℂ)
    (hblocks : ∀ i ∈ t, ∀ j : L, OneInBlock (fiber block j) (S i)) :
    ‖polynomial t a S‖ ≤ 2 ^ Fintype.card L * ‖∑ i ∈ t, a i • T i‖ ∧
    ∀ ε : ν→Bool, ‖∑ v, signValue ε v • projection t a S v‖ ≤
      Fintype.card L * ‖polynomial t a S‖ :=
  ⟨first_estimate t a S block W Hs h0 hB hH T hT hblocks,
    fun ε => second_estimate_fiber t a S block ε hblocks⟩

end
end QuditLemma61.Final
#print axioms QuditLemma61.Final.lemma61
