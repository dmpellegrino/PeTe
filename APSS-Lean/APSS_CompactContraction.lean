module
public import APSS_RademacherMoments
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

public section
open scoped BigOperators NNReal
open Set
namespace APSS

/-- The manuscript's contraction principle on an arbitrary compact subset of
finite-dimensional real space. Each signed continuous sum attains its
maximum; selecting one maximizer per sign (and zero) reduces the nonlinear
side to a finite class exactly. The sign average is normalized by the
cardinality of the sign space. -/
theorem compact_rademacher_moment_contraction (n : ℕ)
    (T : Set (Fin n → ℝ)) (hT : IsCompact T) (hT0 : 0 ∈ T)
    (φ : Fin n → ℝ → ℝ) (L : Fin n → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hL : ∀ i, 0 ≤ L i) (hφ0 : ∀ i, φ i 0 = 0)
    (hφ : ∀ i u v, |φ i u - φ i v| ≤ L i * |u-v|) :
    (((∑ σ : Fin n → Bool, (⨆ t : T, ∑ i, radSign (σ i) * φ i (t.val i))^p) /
      (Fintype.card (Fin n → Bool) : ℝ)) ^ (1/p)) ≤
    (((∑ σ : Fin n → Bool, (⨆ t : T, ∑ i, radSign (σ i) * (L i * t.val i))^p) /
      (Fintype.card (Fin n → Bool) : ℝ)) ^ (1/p)) := by
  classical
  letI : Nonempty T := ⟨⟨0,hT0⟩⟩
  let F (σ : Fin n → Bool) (t : Fin n → ℝ) := ∑ i, radSign (σ i) * φ i (t i)
  let G (σ : Fin n → Bool) (t : Fin n → ℝ) := ∑ i, radSign (σ i) * (L i * t i)
  have hcont (i : Fin n) : Continuous (φ i) := by
    apply LipschitzWith.continuous (K := ⟨L i, hL i⟩)
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq, Real.dist_eq]
    change |φ i u - φ i v| ≤ L i * |u-v|
    exact hφ i u v
  have hF (σ : Fin n → Bool) : Continuous (F σ) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((hcont i).comp (continuous_apply i))
  have hG (σ : Fin n → Bool) : Continuous (G σ) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (continuous_const.mul (continuous_apply i))
  have hmax (σ : Fin n → Bool) : ∃ t : T, ∀ u : T, F σ u.val ≤ F σ t.val := by
    obtain ⟨x,hx,hm⟩ := hT.exists_isMaxOn ⟨0,hT0⟩ (hF σ).continuousOn
    exact ⟨⟨x,hx⟩, fun u => (isMaxOn_iff.mp hm) u.val u.property⟩
  have hmaxG (σ : Fin n → Bool) : ∃ t : T, ∀ u : T, G σ u.val ≤ G σ t.val := by
    obtain ⟨x,hx,hm⟩ := hT.exists_isMaxOn ⟨0,hT0⟩ (hG σ).continuousOn
    exact ⟨⟨x,hx⟩, fun u => (isMaxOn_iff.mp hm) u.val u.property⟩
  choose x hx using hmax
  choose y hy using hmaxG
  have hbF (σ : Fin n → Bool) : BddAbove (Set.range (fun t : T => F σ t.val)) :=
    ⟨F σ (x σ).val, by rintro _ ⟨t,rfl⟩; exact hx σ t⟩
  have hbG (σ : Fin n → Bool) : BddAbove (Set.range (fun t : T => G σ t.val)) :=
    ⟨G σ (y σ).val, by rintro _ ⟨t,rfl⟩; exact hy σ t⟩
  let b : Option (Fin n → Bool) → T := fun k =>
    k.elim ⟨0,hT0⟩ x
  let a : Option (Fin n → Bool) → Fin n → ℝ := fun k => (b k).val
  have hz : ∃ k, ∀ i, a k i = 0 := ⟨none, fun _ => rfl⟩
  have hF_eq (σ : Fin n → Bool) :
      (⨆ k : Option (Fin n → Bool), F σ (a k)) = ⨆ t : T, F σ t.val := by
    apply le_antisymm
    · exact ciSup_le fun k => le_ciSup (hbF σ) (b k)
    · apply ciSup_le
      intro t
      exact (hx σ t).trans (le_ciSup (Set.finite_range (fun k => F σ (a k))).bddAbove (some σ))
  have hG_le (σ : Fin n → Bool) :
      (⨆ k : Option (Fin n → Bool), G σ (a k)) ≤ ⨆ t : T, G σ t.val :=
    ciSup_le fun k => le_ciSup (hbG σ) (b k)
  have hF_non (σ : Fin n → Bool) : 0 ≤ ⨆ t : T, F σ t.val := by
    simpa [F, hφ0] using le_ciSup (hbF σ) (⟨0,hT0⟩ : T)
  have hG_non (σ : Fin n → Bool) : 0 ≤ ⨆ k : Option (Fin n → Bool), G σ (a k) := by
    simpa [G, a, b] using le_ciSup (Set.finite_range (fun k => G σ (a k))).bddAbove
      (none : Option (Fin n → Bool))
  have hfin := finite_rademacher_power_contraction n a φ L p hp hL hφ0 hφ hz
  change (∑ σ, (⨆ k, F σ (a k))^p) ≤ ∑ σ, (⨆ k, G σ (a k))^p at hfin
  have hpow : (∑ σ, (⨆ t : T, F σ t.val)^p) ≤ ∑ σ, (⨆ t : T, G σ t.val)^p := by
    calc
      _ = ∑ σ, (⨆ k, F σ (a k))^p := by simp only [hF_eq]
      _ ≤ ∑ σ, (⨆ k, G σ (a k))^p := hfin
      _ ≤ _ := Finset.sum_le_sum fun σ _ =>
        Real.rpow_le_rpow (hG_non σ) (hG_le σ) (by linarith)
  have hnon : 0 ≤ ∑ σ, (⨆ t : T, F σ t.val)^p :=
    Finset.sum_nonneg fun σ _ => Real.rpow_nonneg (hF_non σ) _
  have hd : 0 ≤ (Fintype.card (Fin n → Bool) : ℝ) := by positivity
  exact Real.rpow_le_rpow (div_nonneg hnon hd)
    (div_le_div_of_nonneg_right hpow hd) (by positivity : 0 ≤ 1/p)

#print axioms compact_rademacher_moment_contraction
end APSS
