/- Identifying the site-letter weighted theorem with the grouped support
   representation in the main integration. -/
import Qudit_V10_WeightedIntegrationSiteObjective
import Qudit_V10_MainIntegrationBasis
import Qudit_V10_BlockReduction
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditMainIntegration
open Classical QuditWeightedIntegration QuditExponentSelection QuditMatrixLeft
open QuditLemma61 QuditLemma61.Stage2 QuditLemma61.Stage3 QuditBlockReduction
noncomputable section
attribute [local instance 10000] QuditMainIntegration.decEqUniform
set_option maxHeartbeats 500000
variable {ν κ : Type*} [Fintype ν] [Fintype κ] {m r : ℕ}

theorem siteSupport_eq_wordSupport (s : (ν → Option (Fin m))) :
    siteSupport s = wordSupport s := by
  ext v
  unfold siteSupport wordSupport
  cases h : s v <;> simp [h]

def siteCoeff (b : (Supports ν r) → (Fin r → Fin m) → ℂ) (s : (ν → Option (Fin m))) : ℂ :=
  if h : (wordSupport s).card = r then
    b ((groupedEquiv (ν:=ν) (A:=Fin m) (d:=r)).symm ⟨s,h⟩).1
      ((groupedEquiv (ν:=ν) (A:=Fin m) (d:=r)).symm ⟨s,h⟩).2
  else 0

theorem siteCoeff_groupWord (b : (Supports ν r) → (Fin r → Fin m) → ℂ) (S : (Supports ν r)) (t : Fin r → Fin m) :
    siteCoeff b (groupWord S t) = b S t := by
  unfold siteCoeff
  rw [dif_pos (by simp [S.property])]
  change b ((groupedEquiv (ν:=ν) (A:=Fin m) (d:=r)).symm
      ((groupedEquiv (ν:=ν) (A:=Fin m) (d:=r)) (S,t))).1
      ((groupedEquiv (ν:=ν) (A:=Fin m) (d:=r)).symm
      ((groupedEquiv (ν:=ν) (A:=Fin m) (d:=r)) (S,t))).2 = _
  rw [Equiv.symm_apply_apply]

theorem siteCoeff_offDegree (b : (Supports ν r) → (Fin r → Fin m) → ℂ) (s : (ν → Option (Fin m)))
    (h : (wordSupport s).card ≠ r) : siteCoeff b s = 0 := dif_neg h

theorem groupWord_transversal (blk : ν → Fin r) (S : (Supports ν r)) (t : Fin r → Fin m)
    (h : retained S.val blk) :
    QuditWeightedIntegration.Transversal blk (groupWord S t) := by
  intro j
  obtain ⟨v,hv,hj⟩ := (retained_iff S.val S.property blk).mp h j
  refine ⟨v,by simp [fiber,hj],by simp [groupWord,hv],?_⟩
  intro u hu hne
  have hbu : blk u = j := by simpa [fiber] using hu
  have hn : u ∉ S.val := by
    intro hus
    have he : (⟨u,hus⟩ : ↥S.val) = ⟨v,hv⟩ := h (hbu.trans hj.symm)
    exact hne (congrArg Subtype.val he)
  simp [groupWord,hn]

theorem siteCoeff_transversal (blk : ν → Fin r) (b : (Supports ν r) → (Fin r → Fin m) → ℂ)
    (hb : ∀ S, ¬ retained S.val blk → ∀ t, b S t = 0) :
    ∀ s, ¬ QuditWeightedIntegration.Transversal blk s → siteCoeff b s = 0 := by
  intro s hs
  by_cases h : (wordSupport s).card = r
  · let p := (groupedEquiv (ν:=ν) (A:=Fin m) (d:=r)).symm ⟨s,h⟩
    have he : groupWord p.1 p.2 = s :=
      congrArg Subtype.val ((groupedEquiv (ν:=ν) (A:=Fin m) (d:=r)).apply_symm_apply ⟨s,h⟩)
    rw [← he,siteCoeff_groupWord]
    exact hb p.1 (fun hp => hs (he ▸ groupWord_transversal blk p.1 p.2 hp)) p.2
  · exact siteCoeff_offDegree b s h

/-- Reindex the sums of site functions whose coefficients vanish outside
    exact degree r. -/
theorem sum_degree_grouped {E : Type*} [AddCommMonoid E] (f : (ν → Option (Fin m)) → E)
    (h : ∀ s, (wordSupport s).card ≠ r → f s = 0) :
    ∑ s, f s = ∑ p : (Supports ν r × (Fin r → Fin m)), f (groupWord p.1 p.2) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun s : (ν → Option (Fin m)) => (wordSupport s).card = r)]
  have hz : ∑ s : {s : (ν → Option (Fin m)) // (wordSupport s).card ≠ r}, f s.val = 0 :=
    Finset.sum_eq_zero (fun s _ => h s.val s.property)
  rw [hz,add_zero]
  symm
  apply Fintype.sum_equiv (groupedEquiv (ν:=ν) (A:=Fin m) (d:=r))
  intro p
  rfl

theorem siteCoeff_operator_eq (Y : ν → Option (Fin m) → Op κ)
    (b : (Supports ν r) → (Fin r → Fin m) → ℂ) :
    (∑ s : (ν → Option (Fin m)), siteCoeff b s • tensorWord Y s) = groupOperator Y b := by
  rw [sum_degree_grouped (r:=r) (fun s => siteCoeff b s • tensorWord Y s)
    (fun s hs => by simp [siteCoeff_offDegree b s hs])]
  simp_rw [siteCoeff_groupWord]
  rw [Fintype.sum_prod_type]
  rfl

theorem siteGroupNorm_eq_groupPart [Nonempty κ] (Y : ν → Option (Fin m) → Op κ)
    (hY : BasisValid Y) (b : (Supports ν r) → (Fin r → Fin m) → ℂ) (S : (Supports ν r)) :
    siteGroupNorm (siteCoeff b) S = ‖matrixHS (groupPart Y b S)‖ := by
  rw [groupPart_parseval Y hY b S,siteGroupNorm]
  congr 1
  have hh : (∑ s : ν → Option (Fin m),
      if siteSupport s = S.val then ‖siteCoeff b s‖^2 else 0) = ∑ t, ‖b S t‖^2 := by
    rw [sum_degree_grouped (r:=r) (fun s => if siteSupport s = S.val then ‖siteCoeff b s‖^2 else 0)
      (fun s hs => by simp [siteCoeff_offDegree b s hs])]
    simp_rw [siteCoeff_groupWord,siteSupport_eq_wordSupport,support_groupWord]
    rw [Fintype.sum_prod_type,Finset.sum_eq_single S]
    · simp
    · intro R _ hR
      have hne : R.val ≠ S.val := fun h => hR (Subtype.ext h)
      simp [hne]
    · simp
  convert hh using 1
  apply Finset.sum_congr (by ext s; simp)
  intro s _
  by_cases he : siteSupport s = S.val <;> simp [he]

theorem weighted_grouped_hermitian [Nonempty κ] (blk : ν → Fin r) (hr : 0<r)
    (Y : ν → Option (Fin m) → Op κ) (hY : BasisValid Y)
    (hYsa : ∀ v i, (Y v i)† = Y v i)
    (hc : Fintype.card (Option (Fin m)) = Fintype.card κ * Fintype.card κ)
    (b : (Supports ν r) → (Fin r → Fin m) → ℂ)
    (hb : ∀ S, ¬ retained S.val blk → ∀ t, b S t = 0)
    (w : (Supports ν r) → ℝ) (hw : QuditWeights.Admissible (fun S : (Supports ν r) => S.val) w) :
    (∑ S : (Supports ν r), w S * ‖matrixHS (groupPart Y b S)‖) ≤
      (384:ℝ)^r * ‖groupOperator Y b‖ := by
  have hi : (@Subtype.fintype (Finset ν) (fun R => R.card = r)
      (fun R => decEqUniform ℕ R.card r) Finset.fintype) =
      (@Subtype.fintype (Finset ν) (fun R => R.card = r)
      (fun R => instDecidableEqNat R.card r) Finset.fintype) := Subsingleton.elim _ _
  have hw' := hw
  rw [hi] at hw'
  have h := weighted_site_objective blk (siteCoeff b) hr (siteCoeff_transversal blk b hb)
    Y hY.1 (fun v i j => by by_cases he : i=j <;> simpa [he] using hY.2 v i j)
    hc hYsa (tensorWord Y)
    (fun s x y => by simpa only [inner_e] using tensorWord_coord Y s x y)
    w hw'
  simp_rw [siteGroupNorm_eq_groupPart Y hY b,siteCoeff_operator_eq Y b] at h
  rw [hi]
  exact h

#print axioms weighted_grouped_hermitian
end
end QuditMainIntegration
