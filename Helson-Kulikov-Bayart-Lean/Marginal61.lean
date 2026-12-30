import Chain61
import SliceMass61
noncomputable section
namespace Helson
open MeasureTheory Real Finset MvPolynomial
variable {n : ℕ} {p κ : ℝ}

def section61 (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (S : Finset (Fin n)) (x : Fin n → ℂ) :=
  normPoly61 κ (marg61 p (polynomialDensity κ P) S x) (maskPoly61 S x P)

def setLoss61 (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (S : Finset (Fin n)) :=
  jointDeficit p (marg61 p (polynomialDensity κ P) S)

theorem set_increment61 (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) :
    let a := marg61 p (polynomialDensity κ P) S
    let g := fun x => polynomialMarginal p κ (section61 p κ P S x) i
    let h := setLoss61 p κ P
    Integrable (fun x => a x * diskDeficit p (g x)) (bergmanLaw n p) ∧
    h (insert i S) - h S = (∫ x, a x * diskDeficit p (g x) ∂bergmanLaw n p) ∧
    0 ≤ h (insert i S) - h S := by
  intro a g h
  have hn (x) : ∫ y, polynomialDensity κ (section61 p κ P S x) y ∂bergmanLaw n p = 1 :=
    normPoly61_mass hp hk _ (sliceMass61 p κ P S x)
  have ha (x : Fin n → ℂ) (z : ℂ) : a (Function.update x i z) = a x := by
    have e : mask61 S (Function.update x i z) = mask61 S x := by
      funext y j
      by_cases hj : j = i
      · subst j; simp [mask61,hi]
      · simp [mask61,hj]
    unfold a marg61
    rw [e]
  have hc := marg61_cont hp (polynomial_cont hk P)
  have nn := marg61_nonneg p (polynomial_nonneg κ P)
  have ht := increment61 hp i (hc S) (nn S) (hc (insert i S)) (nn (insert i S)) ha g
    (fun x => poly_marginal_cont hp hk _ i) (fun x => poly_marginal_nonneg p κ _ i)
    (fun x => poly_marginal_mass hp hk _ (hn x) i) (by
      intro x
      filter_upwards [norm_coord61 hp hk _ (sliceMass61 p κ P S x) i] with z hz
      rw [sliceCoord61 p κ P S hi]
      exact hz)
  refine ⟨ht.1,ht.2,le_trans ?_ ht.2.ge⟩
  exact integral_nonneg fun x => mul_nonneg (nn S x) (deficit_coord61 hp hk hu _ (hn x) i)

#print axioms set_increment61

theorem integrated_increments61 (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (U S : Finset (Fin n)) (hd : Disjoint U S) :
    let a := marg61 p (polynomialDensity κ P) S
    let g := fun x => polynomialMarginal p κ (section61 p κ P S x)
    incrementSum (setLoss61 p κ P) U S =
      ∫ x, a x * (∑ j ∈ U, diskDeficit p (g x j)) ∂bergmanLaw n p := by
  intro a g
  have ht (j) (hj : j ∈ U) :=
    set_increment61 hp hk hu P S (i := j) (disjoint_left.mp hd hj)
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ fun j hj => (ht j hj).1]
  exact sum_congr rfl fun j hj => (ht j hj).2.1

#print axioms integrated_increments61
theorem frozen61 (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin n) ℂ) (S : Finset (Fin n)) {i : Fin n} (hi : i ∈ S)
    (x : Fin n → ℂ) :
    diskDeficit p (polynomialMarginal p κ (section61 p κ P S x) i) = 0 := by
  let Q := section61 p κ P S x
  have hn : ∫ y, polynomialDensity κ Q y ∂bergmanLaw n p = 1 :=
    normPoly61_mass hp hk _ (sliceMass61 p κ P S x)
  have e (y : Fin n → ℂ) (z : ℂ) : eval (Function.update y i z) (maskPoly61 S x P) =
      eval y (maskPoly61 S x P) := by
    rw [mask_eval61,mask_eval61]
    apply congrArg (fun u : Fin n → ℂ => eval u P)
    funext j
    by_cases hj : j = i
    · subst j; simp [hi]
    · simp [hj]
  have f : polynomialMarginal p κ Q i = (fun _ => 1) := by
    funext z
    refine Eq.trans ?_ hn
    unfold polynomialMarginal coordDensity
    apply integral_congr_ae
    filter_upwards with y
    unfold polynomialDensity Q section61 normPoly61
    split <;> simp [e]
  change diskDeficit p (polynomialMarginal p κ Q i) = 0
  rw [f]
  change -(∫ z, ent 1 (diskV p z) ∂bergman p) - p/(p-1) = 0
  simp [ent,disk_log_value hp]

theorem summed_loss61 (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (U S : Finset (Fin n)) (hd : Disjoint U S)
    (he : U ∪ S = univ) :
    incrementSum (setLoss61 p κ P) U S =
      ∫ x, marg61 p (polynomialDensity κ P) S x *
        marginalLoss p (polynomialMarginal p κ (section61 p κ P S x)) ∂bergmanLaw n p := by
  refine (integrated_increments61 hp hk hu P U S hd).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  apply congrArg (fun a : ℝ => marg61 p (polynomialDensity κ P) S x * a)
  unfold marginalLoss
  apply sum_subset (subset_univ _)
  intro i _ hi
  have h : i ∈ U ∪ S := he.symm ▸ mem_univ i
  exact frozen61 hp hk P S ((mem_union.mp h).resolve_left hi) x

#print axioms summed_loss61
end Helson
