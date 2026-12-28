import FarmerJohnson.CZeroFlatten
import FarmerJohnson.ZZZZZZIntegralFactorization

open scoped ENNReal NNReal BigOperators
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open Set
namespace FarmerJohnson.IntegralBlock
noncomputable section

variable {A B Y : Type*} [MetricSpace A] [MetricSpace B] [PseudoMetricSpace Y]

theorem transport_nonextension (e : A → B) (he : Isometry e) (S : Set A) (T : S → Y)
    (hcomp : IsCompact S) (hcount : S.Countable) (K : ENNReal)
    (hK : Summing.piLExtended T 1 ≤ K)
    (hbad : ¬ ∃ F : A → Y, ∃ L : NNReal, LipschitzWith L F ∧ ∀ x : S, F x = T x) :
    ∃ R : Set B, ∃ T' : R → Y, IsCompact R ∧ R.Countable ∧
      Summing.piLExtended T' 1 ≤ K ∧
      ¬ ∃ G : B → Y, ∃ L : NNReal, LipschitzWith L G ∧ ∀ x : R, G x = T' x := by
  let R := e '' S
  let f : S → R := fun x => ⟨e x.val,⟨x.val,x.property,rfl⟩⟩
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    exact he.dist_eq x.val y.val
  have hfS : Function.Surjective f := by
    rintro ⟨b,⟨a,ha,rfl⟩⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  let E : S ≃ R := Equiv.ofBijective f ⟨hf.injective,hfS⟩
  have hSymm : Isometry E.symm := by
    apply Isometry.of_dist_eq
    intro x y
    have h := hf.dist_eq (E.symm x) (E.symm y)
    change dist (E (E.symm x)) (E (E.symm y)) = _ at h
    rw [E.apply_symm_apply,E.apply_symm_apply] at h
    exact h.symm
  let T' := T ∘ E.symm
  refine ⟨R,T',hcomp.image he.continuous,hcount.image e,?_,?_⟩
  · exact (Summing.piLExtended_precompose T _ hSymm.lipschitz 1 (by norm_num)).trans hK
  · rintro ⟨G,L,hG,hGext⟩
    apply hbad
    refine ⟨G∘e,L,by simpa using hG.comp he.lipschitz,?_⟩
    intro x
    have h := hGext (f x)
    change G (e x.val) = T (E.symm (E x)) at h
    rwa [E.symm_apply_apply] at h

theorem exists_scalar_cZero_graph_obstruction :
    ∃ s : ObsNets, ∃ R : Set ScalarCZero, ∃ T : R → lp (ObsTarget s) 2,
      IsCompact R ∧ R.Countable ∧ Summing.piLExtended T 1 ≤ ENNReal.ofReal 16 ∧
      (∀ (n : ℕ) (x : Fin n → lp (ObsTarget s) 2),
        ∑ i, ‖x i‖^2 ≤ 36 * (((2:ℝ)^n)⁻¹ *
          ∑ r : Fin n → Bool, ‖∑ i, Rademacher.sign (r i) • x i‖^2)) ∧
      ¬ ∃ G : ScalarCZero → lp (ObsTarget s) 2, ∃ L : NNReal,
        LipschitzWith L G ∧ ∀ x : R, G x = T x := by
  classical
  let ι := fun j => GrothTrace.SignCube (obstructionDim j)
  letI (j : ℕ) : Encodable (ι j) := Fintype.toEncodable _
  obtain ⟨s,hc,hn,hπ,hcotype,hbad⟩ := exists_global_graph_obstruction
  obtain ⟨R,T,hR,hRn,hT,hno⟩ := transport_nonextension (flattenCZero ι)
    (flattenCZero_isometry ι) (obsSet s) (obsMap s) hc hn _ hπ hbad
  exact ⟨s,R,T,hR,hRn,hT,hcotype,hno⟩

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.transport_nonextension
#print axioms FarmerJohnson.IntegralBlock.exists_scalar_cZero_graph_obstruction
