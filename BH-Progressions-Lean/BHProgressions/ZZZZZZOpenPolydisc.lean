import BHProgressions.ZZZZPolynomialTransfer
import Mathlib.Topology.Algebra.MvPolynomial

/-! The open unit polydisc used in the manuscript and the closed
unit polydisc used in the checked theorems have identical supremum
norms for every polynomial in finitely many complex variables. -/

noncomputable section

namespace BHProgressions.OpenPolydisc
open PolynomialBridge

variable {ι : Type*} [Fintype ι]

def OpenDisc (ι : Type*) := {z : ι → ℂ // ∀ i, ‖z i‖ < 1}

def openSup (P : MvPolynomial ι ℂ) : ℝ :=
  sSup (Set.range fun z : OpenDisc ι => ‖MvPolynomial.eval z.val P‖)

def closedSup (P : MvPolynomial ι ℂ) : ℝ :=
  sSup (Set.range fun z : Polydisc ι => ‖evalOnPolydisc P z‖)

theorem closedRange_bdd (P : MvPolynomial ι ℂ) :
    BddAbove (Set.range fun z : Polydisc ι => ‖evalOnPolydisc P z‖) := by
  classical
  refine ⟨∑ a ∈ P.support, ‖P.coeff a‖, ?_⟩
  rintro _ ⟨z, rfl⟩
  change ‖MvPolynomial.eval z.val P‖ ≤ _
  rw [MvPolynomial.eval_eq']
  calc
    _ ≤ ∑ a ∈ P.support, ‖P.coeff a * ∏ i, z.val i ^ a i‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (PolydiscBound.monomial_norm_le_one a z.val z.property)

theorem openRange_bdd (P : MvPolynomial ι ℂ) :
    BddAbove (Set.range fun z : OpenDisc ι => ‖MvPolynomial.eval z.val P‖) := by
  obtain ⟨M,hM⟩ := closedRange_bdd P
  refine ⟨M, ?_⟩
  rintro _ ⟨z,rfl⟩
  exact hM ⟨⟨z.val, fun i => (z.property i).le⟩,rfl⟩

omit [Fintype ι] in
theorem openRange_nonempty (P : MvPolynomial ι ℂ) :
    (Set.range fun z : OpenDisc ι => ‖MvPolynomial.eval z.val P‖).Nonempty :=
  ⟨_,⟨⟨fun _ => 0, by simp⟩,rfl⟩⟩

omit [Fintype ι] in
theorem closedRange_nonempty (P : MvPolynomial ι ℂ) :
    (Set.range fun z : Polydisc ι => ‖evalOnPolydisc P z‖).Nonempty :=
  ⟨_,⟨⟨fun _ => 0, by simp⟩,rfl⟩⟩

theorem openSup_le_closedSup (P : MvPolynomial ι ℂ) : openSup P ≤ closedSup P := by
  apply csSup_le (openRange_nonempty P)
  rintro _ ⟨z,rfl⟩
  exact le_csSup (closedRange_bdd P) ⟨⟨z.val, fun i => (z.property i).le⟩, rfl⟩

/-- Radially approximating a boundary point by interior points proves
the closed-disc pointwise bound by the open-disc supremum. -/
theorem closed_eval_le_openSup (P : MvPolynomial ι ℂ) (z : Polydisc ι) :
    ‖evalOnPolydisc P z‖ ≤ openSup P := by
  let f : ℝ → ℝ := fun t => ‖MvPolynomial.eval (fun i => (t:ℂ)*z.val i) P‖
  have hzcont : Continuous (fun t : ℝ => fun i : ι => (t:ℂ)*z.val i) :=
    continuous_pi fun i => Complex.continuous_ofReal.mul continuous_const
  have hf : Continuous f := ((MvPolynomial.continuous_eval P).comp hzcont).norm
  have hclosed : IsClosed {t : ℝ | f t ≤ openSup P} := isClosed_le hf continuous_const
  have hsub : Set.Ioo (0:ℝ) 1 ⊆ {t : ℝ | f t ≤ openSup P} := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have hnorm : ∀ i : ι, ‖(t:ℂ)*z.val i‖ < 1 := by
      intro i
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact (mul_le_of_le_one_right ht0 (z.property i)).trans_lt ht.2
    exact le_csSup (openRange_bdd P) ⟨⟨fun i => (t:ℂ)*z.val i, hnorm⟩, rfl⟩
  have hclos := hclosed.closure_subset_iff.mpr hsub
  have h1 : (1:ℝ) ∈ closure (Set.Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨by norm_num, le_rfl⟩
  have h := hclos h1
  change f 1 ≤ openSup P at h
  simpa [f, evalOnPolydisc] using h

/-- Supremum equality, not just equality for homogeneous polynomials. -/
theorem openSup_eq_closedSup (P : MvPolynomial ι ℂ) : openSup P = closedSup P := by
  apply le_antisymm (openSup_le_closedSup P)
  apply csSup_le (closedRange_nonempty P)
  rintro _ ⟨z,rfl⟩
  exact closed_eval_le_openSup P z

/-- The exact norm appearing in the assembled finite-dimensional theorem. -/
theorem openSup_eq_polydiscSup {d : ℕ} (P : PolynomialTransfer.Poly d) :
    openSup P = PolynomialTransfer.polydiscSup P :=
  openSup_eq_closedSup P

end BHProgressions.OpenPolydisc
end

#print axioms BHProgressions.OpenPolydisc.closedRange_bdd
#print axioms BHProgressions.OpenPolydisc.openRange_bdd
#print axioms BHProgressions.OpenPolydisc.openSup_le_closedSup
#print axioms BHProgressions.OpenPolydisc.closed_eval_le_openSup
#print axioms BHProgressions.OpenPolydisc.openSup_eq_closedSup
#print axioms BHProgressions.OpenPolydisc.openSup_eq_polydiscSup
