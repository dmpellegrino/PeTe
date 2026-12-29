/- Section 3: from the family of weighted residual inequalities to the
   support ℓ_p bound, then to the coefficient and d-th root bound. -/
import Qudit_V10_ExponentSelection
import Qudit_V10_ExponentBlei
import Qudit_V10_ExponentArithmetic
import Qudit_V10_Lemma22
open scoped BigOperators Topology
open Classical Filter
noncomputable section
namespace QuditExponentDeduction
open QuditExponentSelection

variable {ν : Type*} [Fintype ν] [Nonempty ν] {d : ℕ}

def residual (a : Supports ν d → ℝ) (j : Fin d) (R : Supports ν (d-j)) :=
  Real.sqrt (cSquare a R.val)

theorem residual_sq (a : Supports ν d → ℝ) (j : Fin d) (R : Supports ν (d-j)) :
    residual a j R ^ 2 = cSquare a R.val := by
  apply Real.sq_sqrt
  unfold cSquare
  exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)

theorem exists_nested_choice (a : Supports ν d → ℝ) :
    ∃ rho : ℕ → Finset ν → ν, ValidChoice rho d ∧
      ∀ j : Fin d, mixed rho a j ≤ ((d-j.val : ℕ) : ℝ) *
        QuditWeights.W (fun R : Supports ν (d-j) => R.val) (residual a j) := by
  have hex : ∀ j : Fin d, ∃ f : Supports ν (d-j) → ν,
      (∀ R, f R ∈ R.val) ∧
      (∑ v, Real.sqrt (∑ R : Supports ν (d-j), if f R = v then cSquare a R.val else 0)) ≤
        ((d-j.val : ℕ) : ℝ) * QuditWeights.W (fun R : Supports ν (d-j) => R.val) (residual a j) := by
    intro j
    obtain ⟨lam,x,rho,hlam,hx,hrel,hcomp,hW,hobj,hzero,hmem,hchoice⟩ :=
      QuditWeights.lemma22 (fun R : Supports ν (d-j) => R.val) (residual a j) (d-j)
        (by omega) (fun R => R.property) (fun R => Real.sqrt_nonneg _)
    refine ⟨rho,hmem,?_⟩
    simpa only [QuditWeights.pickLoad, Finset.sum_filter, residual_sq] using hchoice
  choose f hf hfb using hex
  let rho : ℕ → Finset ν → ν := fun j R =>
    if hj : j < d then
      if hR : R.card = d-j then f ⟨j,hj⟩ ⟨R,hR⟩ else Classical.choice inferInstance
    else Classical.choice inferInstance
  have hv : ValidChoice rho d := by
    intro j R hj hR
    simp only [rho, dif_pos hj, dif_pos hR]
    exact hf ⟨j,hj⟩ ⟨R,hR⟩
  refine ⟨rho,hv,?_⟩
  intro j
  refine (nested_mixed_bound rho hv a j).trans ?_
  have hEq : ∀ R : Supports ν (d-j), rho j R.val = f j R := by
    intro R
    simp only [rho, dif_pos j.isLt, dif_pos R.property]
  simp_rw [hEq]
  exact hfb j

/-- The weighted family (*) of Section 3 is the only mathematical estimate
    assumed here, plus the final coefficient comparison in the wrapper below.
    Site ordering, Blei, and arithmetic are proved rather than assumed. -/
theorem support_bound (hd : 0 < d) (a : Supports ν d → ℝ) (ha : ∀ S, 0 ≤ a S)
    (B K : ℝ) (hB : 0 ≤ B) (hK : 0 < K)
    (hW : ∀ j : Fin d, ((d-j.val : ℕ) : ℝ) *
      QuditWeights.W (fun R : Supports ν (d-j) => R.val) (residual a j) ≤
        B * K ^ ((j.val : ℝ)/2)) :
    (∑ S, a S ^ (2*(d:ℝ)/((d:ℝ)+1))) ^ (((d:ℝ)+1)/(2*(d:ℝ))) ≤
      B * K ^ (((d:ℝ)-1)/4) := by
  obtain ⟨rho,hrho,hmix⟩ := exists_nested_choice a
  let loc := fun S : Supports ν d => fun j : Fin d => picked rho S.val j
  have hinj : Function.Injective loc := order_injective rho hrho
  have hblei := QuditExponentBlei.blei hd a ha loc hinj
  have hm : ∀ j : Fin d, 0 ≤ QuditExponentBlei.mixed a loc j :=
    fun j => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hub : ∀ j : Fin d, QuditExponentBlei.mixed a loc j ≤ B * K ^ ((j.val : ℝ)/2) := by
    intro j
    exact (hmix j).trans (hW j)
  exact hblei.trans (QuditExponentArithmetic.mixed_product d hd K B hK hB _ hm hub)

/-- Fixed-degree bound, given the weighted residual estimate and
    Hilbert–Schmidt-to-coefficient comparison. -/
theorem coefficient_final (hd : 0 < d) (a : Supports ν d → ℝ) (ha : ∀ S, 0 ≤ a S)
    (B K N : ℝ) (hB : 0 ≤ B) (hK : 2 ≤ K)
    (hW : ∀ j : Fin d, ((d-j.val : ℕ) : ℝ) *
      QuditWeights.W (fun R : Supports ν (d-j) => R.val) (residual a j) ≤
        B * K ^ ((j.val : ℝ)/2))
    (hcoeff : N ≤ Real.sqrt (K^2-1) *
        (∑ S, a S ^ (2*(d:ℝ)/((d:ℝ)+1))) ^ (((d:ℝ)+1)/(2*(d:ℝ)))) :
    N ≤ B * K ^ (((d:ℝ)+3)/4) := by
  apply QuditExponentArithmetic.coefficient_bound d hd K B N _ hK hB _ hcoeff
  · exact support_bound hd a ha B K hB (by linarith) hW
  · exact Real.rpow_nonneg (Finset.sum_nonneg (fun S _ => Real.rpow_nonneg (ha S) _)) _

end QuditExponentDeduction
#print axioms QuditExponentDeduction.exists_nested_choice
#print axioms QuditExponentDeduction.support_bound
#print axioms QuditExponentDeduction.coefficient_final
