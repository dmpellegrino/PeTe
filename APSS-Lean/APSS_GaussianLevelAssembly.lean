import APSS_Pitt_10
import APSS_LevelRank
import APSS_TruncatedLipschitz
import Mathlib.Data.Fin.Tuple.Sort
import APSS_MatrixSupremaMoments

open MeasureTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Reindexing by a permutation preserves the count of each level. -/
theorem level_count_perm {M : ℕ} (level : Fin M → ℕ)
    (e : Equiv.Perm (Fin M)) (h : ℕ) :
    (Finset.univ.filter (fun i => level (e i) = h)).card =
      (Finset.univ.filter (fun i => level i = h)).card := by
  classical
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    simpa using hi
  · intro i hi j hj hij
    exact e.injective hij
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simpa using hj

/-- The finite pointwise maximum is invariant under a permutation of tests. -/
theorem level_max_perm {M d : ℕ} [Nonempty (Fin M)]
    (f : Fin M → GSpace d → ℝ) (e : Equiv.Perm (Fin M)) :
    Finset.univ.sup' Finset.univ_nonempty (fun j => f (e j)) =
      Finset.univ.sup' Finset.univ_nonempty f := by
  funext x
  simp only [Finset.sup'_apply]
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun j _ =>
      Finset.le_sup' (fun i => f i x) (Finset.mem_univ (e j)))
  · apply Finset.sup'_le
    intro j _
    simpa only [Equiv.apply_symm_apply] using
      (Finset.le_sup' (fun i => f (e i) x) (Finset.mem_univ (e.symm j)))

/-- The squared scale used in the manuscript is the minimum of the global
weak-variance bound and the decaying local bound. -/
def levelSigma (L E : ℝ) (h : ℕ) : ℝ≥0 :=
  ⟨Real.sqrt (max 0 (min (1/L) (E/(h:ℝ)))), Real.sqrt_nonneg _⟩

theorem levelSigma_bounds {L E : ℝ} (hL : 0 < L) (hE : 0 < E)
    {h : ℕ} (hh : 0 < h) :
    0 < levelSigma L E h ∧
    ((levelSigma L E h : ℝ)^2)*L ≤ 1 ∧
    (h:ℝ)*((levelSigma L E h : ℝ)^2) ≤ E := by
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  have ha : 0 < min (1/L) (E/(h:ℝ)) := lt_min (by positivity) (by positivity)
  have hs : (levelSigma L E h : ℝ)^2 = min (1/L) (E/(h:ℝ)) := by
    change (Real.sqrt (max 0 (min (1/L) (E/(h:ℝ)))))^2 = _
    rw [max_eq_right ha.le,Real.sq_sqrt ha.le]
  refine ⟨?_, ?_, ?_⟩
  · change 0 < Real.sqrt (max 0 (min (1/L) (E/(h:ℝ))))
    rw [max_eq_right ha.le]
    exact Real.sqrt_pos.mpr ha
  · rw [hs]
    exact (le_div_iff₀ hL).mp (min_le_left _ _)
  · rw [hs,mul_comm (h:ℝ)]
    exact (le_div_iff₀ hh').mp (min_le_right _ _)

/-- Ranked Gaussian bound for an unsorted indexed family: the level counts
alone give the required rank bound, after sorting by level. -/
theorem gaussian_level_maximum {d M : ℕ} [Nonempty (Fin M)]
    (hd : 0 < d) (f : Fin M → GSpace d → ℝ)
    (level : Fin M → ℕ) (hpos : ∀ j, 0 < level j)
    {L A E γ : ℝ} (hL : 0 < L) (hA : 0 ≤ A) (hE : 0 < E)
    (hcount : ∀ h : ℕ, 0 < h →
      ((Finset.univ.filter fun j => level j = h).card : ℝ) ≤
        Real.exp (L+A*(h:ℝ)))
    (hf : ∀ j, LipschitzWith (levelSigma L E (level j)) (f j))
    (hmean : ∀ j, (∫ x, f j x ∂stdGaussianE d) ≤ γ)
    (hnonneg : ∀ j x, 0 ≤ f j x) :
    let F := Finset.univ.sup' Finset.univ_nonempty f
    Integrable F (stdGaussianE d) ∧
      (∫ x, F x ∂stdGaussianE d) ≤ γ + 3*Real.sqrt (1+(A+1)*E) := by
  classical
  intro F
  let e := Tuple.sort level
  let g : Fin M → GSpace d → ℝ := fun j => f (e j)
  let l : Fin M → ℕ := fun j => level (e j)
  let σ : Fin M → ℝ≥0 := fun j => levelSigma L E (l j)
  have hc (h : ℕ) (hh : 0 < h) :
      ((Finset.univ.filter fun j => l j = h).card : ℝ) ≤ Real.exp (L+A*(h:ℝ)) := by
    change ((Finset.univ.filter fun j => level (e j) = h).card : ℝ) ≤ _
    rw [level_count_perm]
    exact hcount h hh
  have hl (j : Fin M) : 0 < l j := hpos (e j)
  have hr (j : Fin M) := level_rank_bound l (Tuple.monotone_sort level) hl hA hc j
  have hB (j : Fin M) := levelSigma_bounds hL hE (hl j)
  have hK : 0 < 1+(A+1)*E := by positivity
  have hv (j : Fin M) :
      (σ j : ℝ)^2 * rankLog j.val ≤ (Real.sqrt (1+(A+1)*E))^2 := by
    rw [Real.sq_sqrt hK.le]
    have hh : (1:ℝ) ≤ (l j:ℝ) := by exact_mod_cast hl j
    have H := ranked_level_scale ((j.val:ℝ)+1) (l j) L A (σ j) E (by positivity)
      hh hL hA (hr j) ((le_div_iff₀ hL).mpr (hB j).2.1) (hB j).2.2
    rw [rankLog, show (j.val:ℝ)+2 = (j.val:ℝ)+1+1 by ring]
    exact H
  have H := ranked_uncentered_maximum hd g σ (fun j => (hB j).1)
    (fun j => hf (e j)) (Real.sqrt_pos.mpr hK) hv
    (fun j => hmean (e j)) (fun j => hnonneg (e j))
  rw [level_max_perm f e] at H
  exact H
/-- The two energy estimates are combined without losing a constant. -/
theorem truncated_level_lipschitz {m n : ℕ} {η : Type*} [Nonempty η]
    (B : Fin m → Fin n → ℝ) (x : η → Fin n → ℝ) (y : η → Fin m → ℝ)
    {L E : ℝ} {h : ℕ}
    (hglobal : ∀ k, (∑ i, ∑ j, (B i j)^2 * (x k j)^2 * (y k i)^2) ≤ 1/L)
    (hlocal : ∀ k, (∑ i, ∑ j, (B i j)^2 * (x k j)^2 * (y k i)^2) ≤ E/(h:ℝ)) :
    LipschitzWith (levelSigma L E h) (gaussianTruncatedSup B x y) := by
  apply gaussianTruncatedSup_lipschitz_of_energy
  intro k
  have H := le_min (hglobal k) (hlocal k)
  change _ ≤ (Real.sqrt (max 0 (min (1/L) (E/(h:ℝ)))))^2
  rw [Real.sq_sqrt (le_max_left _ _)]
  exact H.trans (le_max_right _ _)

/-- The maximum of the Gaussian tests controls the expected operator norm
with the exact deterministic reduction coefficient. Integrability of the
operator follows from the pointwise domination and measurable entries. -/
theorem gaussian_level_operator_bound {d M m n : ℕ} [Nonempty (Fin M)]
    (hd : 0 < d) (f : Fin M → GSpace d → ℝ)
    (level : Fin M → ℕ) (hpos : ∀ j, 0 < level j)
    {L A E γ C p q : ℝ} (hL : 0 < L) (hA : 0 ≤ A) (hE : 0 < E)
    (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C)
    (hcount : ∀ h : ℕ, 0 < h →
      ((Finset.univ.filter fun j => level j = h).card : ℝ) ≤
        Real.exp (L+A*(h:ℝ)))
    (hf : ∀ j, LipschitzWith (levelSigma L E (level j)) (f j))
    (hmean : ∀ j, (∫ x, f j x ∂stdGaussianE d) ≤ γ)
    (hnonneg : ∀ j x, 0 ≤ f j x)
    (X : Fin m → Fin n → GSpace d → ℝ)
    (hX : ∀ i j, Measurable (X i j))
    (hdom : ∀ x, matrixOperator p q (fun i j => X i j x) ≤
      C * Finset.univ.sup' Finset.univ_nonempty (fun j => f j x)) :
    let G := fun x => matrixOperator p q (fun i j => X i j x)
    Integrable G (stdGaussianE d) ∧
      (∫ x, G x ∂stdGaussianE d) ≤ C*(γ + 3*Real.sqrt (1+(A+1)*E)) := by
  intro G
  let F := Finset.univ.sup' Finset.univ_nonempty f
  obtain ⟨hi,he⟩ := gaussian_level_maximum hd f level hpos hL hA hE hcount hf hmean hnonneg
  have hm : Measurable G := matrixOperator_measurable hp hq X hX
  have hF : ∀ x, G x ≤ C*F x := by
    intro x
    simpa only [F,Finset.sup'_apply] using hdom x
  have hiC : Integrable (fun x => C*F x) (stdGaussianE d) := hi.const_mul C
  have hiG : Integrable G (stdGaussianE d) :=
    hiC.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (matrixOperator_nonneg hp hq _)]
      exact hF x)
  refine ⟨hiG, (integral_mono hiG hiC hF).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he hC

#print axioms level_count_perm
#print axioms level_max_perm
#print axioms levelSigma_bounds
#print axioms gaussian_level_maximum
#print axioms truncated_level_lipschitz
#print axioms gaussian_level_operator_bound
end
end APSS

