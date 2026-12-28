import BHProgressions.ZZZZZZZPublishedTheorems
import BHProgressions.ZZZZZZBlaschkeMain

/-! Published Theorem B(2): ordinary BH-norm violations with at
least two maximal coefficients and arbitrarily large degrees.
The finite variables may be indexed by Fin n, by reindexing the
homogenized Blaschke construction. -/

open scoped BigOperators

namespace BHProgressions.PublishedTheorems
open PolynomialBridge PolynomialTransfer BlaschkeMain BlaschkeParameters

theorem coefficientQSum_rename {ι κ : Type*}
    (f : ι → κ) (hf : Function.Injective f)
    (P : MvPolynomial ι ℂ) (q : ℝ) :
    coefficientQSum (MvPolynomial.rename f P) q = coefficientQSum P q := by
  classical
  unfold coefficientQSum
  rw [MvPolynomial.support_rename_of_injective hf, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro a _
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
  · exact (Finsupp.mapDomain_injective hf).injOn

theorem repeated_max_rename {ι κ : Type*}
    (f : ι → κ) (hf : Function.Injective f) (P : MvPolynomial ι ℂ)
    (h : ∃ a ∈ P.support, ∃ b ∈ P.support, b ≠ a ∧
      ‖P.coeff a‖ = ‖P.coeff b‖ ∧
      ∀ j ∈ P.support, ‖P.coeff j‖ ≤ ‖P.coeff a‖) :
    ∃ a ∈ (MvPolynomial.rename f P).support,
      ∃ b ∈ (MvPolynomial.rename f P).support, b ≠ a ∧
      ‖(MvPolynomial.rename f P).coeff a‖ = ‖(MvPolynomial.rename f P).coeff b‖ ∧
      ∀ j ∈ (MvPolynomial.rename f P).support,
        ‖(MvPolynomial.rename f P).coeff j‖ ≤ ‖(MvPolynomial.rename f P).coeff a‖ := by
  classical
  obtain ⟨a, ha, b, hb, hne, he, hmax⟩ := h
  rw [MvPolynomial.support_rename_of_injective hf]
  refine ⟨a.mapDomain f, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
    b.mapDomain f, Finset.mem_image.mpr ⟨b, hb, rfl⟩,
    fun h => hne ((Finsupp.mapDomain_injective hf) h), ?_, ?_⟩
  · simpa only [MvPolynomial.coeff_rename_mapDomain f hf] using he
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    simpa only [MvPolynomial.coeff_rename_mapDomain f hf] using hmax k hk

/-- Theorem B(2), with the ordinary BH coefficient norm and exactly
n finite variables. No conditional estimates or support hypotheses. -/
theorem theoremB_two (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ 0 < m ∧ ∃ n : ℕ, 2 ≤ n ∧
      ∃ P : Poly n, P.IsHomogeneous m ∧ polydiscSup P < BHNorm P m ∧
        ∃ a ∈ P.support, ∃ b ∈ P.support, b ≠ a ∧
          ‖P.coeff a‖ = ‖P.coeff b‖ ∧
          ∀ j ∈ P.support, ‖P.coeff j‖ ≤ ‖P.coeff a‖ := by
  obtain ⟨k, hk, hM⟩ := BlaschkeParameters.arbitrarily_large_degree M
  let n := Fintype.card (Option (Fin (dimension k)))
  let f : Option (Fin (dimension k)) ≃ Fin n := Fintype.equivFin _
  let P : Poly n := MvPolynomial.rename f (witness k)
  have hn : 2 ≤ n := by
    dsimp [n]
    rw [Fintype.card_option, Fintype.card_fin]
    exact (dimension_ge_two k hk).trans (Nat.le_succ _)
  have hm := degree_positive k hk
  have hP : P.IsHomogeneous (degree k) := by
    exact (witness_homogeneous k hk).rename_isHomogeneous
  have hsup : polydiscSup P ≤ 1 := by
    unfold polydiscSup
    let z0 : Polydisc (Fin n) := ⟨fun _ => 0, by simp⟩
    apply csSup_le (show (Set.range fun z : Polydisc (Fin n) =>
      ‖evalOnPolydisc P z‖).Nonempty from ⟨_, z0, rfl⟩)
    rintro _ ⟨z, rfl⟩
    change ‖MvPolynomial.eval z.val (MvPolynomial.rename f (witness k))‖ ≤ 1
    rw [MvPolynomial.eval_rename]
    exact witness_bound k (z.val ∘ f) (fun i => z.property (f i))
  have hnorm : 1 < BHNorm P (degree k) := by
    unfold BHNorm
    change 1 < Real.rpow (coefficientQSum P (Witness.bhExponent (degree k)))
      (1/Witness.bhExponent (degree k))
    apply Real.one_lt_rpow
    · dsimp [P]
      rw [coefficientQSum_rename f f.injective]
      exact witness_qsum_gt_one k hk
    · unfold Witness.bhExponent
      positivity
  exact ⟨degree k, hM, hm, n, hn, P, hP, hsup.trans_lt hnorm,
    repeated_max_rename f f.injective (witness k) (witness_two_maximal k hk)⟩

end BHProgressions.PublishedTheorems

#print axioms BHProgressions.PublishedTheorems.coefficientQSum_rename
#print axioms BHProgressions.PublishedTheorems.repeated_max_rename
#print axioms BHProgressions.PublishedTheorems.theoremB_two
