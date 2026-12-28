import FarmerJohnson.CKScalarCutoff

/-! Dilation and translation of a fixed smooth cutoff with arbitrary
positive radii. Closed supports are pairwise disjoint, escape to
positive infinity, and satisfy the exact gluing Lipschitz budget. -/
open scoped ContDiff
open Filter Topology
namespace FarmerJohnson.CK
noncomputable section

def cutoffLeft (r : ℕ → NNReal) : ℕ → ℝ
  | 0 => 1
  | j+1 => cutoffLeft r j + 2*(r j:ℝ) + 1

def cutoffCenter (r : ℕ → NNReal) (j : ℕ) : ℝ :=
  cutoffLeft r j + (r j:ℝ)

def placedCutoff (r : ℕ → NNReal) (j : ℕ) (x : ℝ) : ℝ :=
  baseCutoff ((x-cutoffCenter r j)/(r j:ℝ))

theorem cutoffLeft_ge (r : ℕ → NNReal) (j : ℕ) : (j:ℝ)+1 ≤ cutoffLeft r j := by
  induction j with
  | zero => simp [cutoffLeft]
  | succ j ih =>
      rw [cutoffLeft,Nat.cast_succ]
      have h : 0 ≤ (r j:ℝ) := NNReal.coe_nonneg _
      linarith

theorem cutoffLeft_monotone (r : ℕ → NNReal) : Monotone (cutoffLeft r) :=
  monotone_nat_of_le_succ fun j => by
    rw [cutoffLeft]
    have h : 0 ≤ (r j:ℝ) := NNReal.coe_nonneg _
    linarith

theorem placedCutoff_unit (r : ℕ → NNReal) (j : ℕ) (x : ℝ) :
    0 ≤ placedCutoff r j x ∧ placedCutoff r j x ≤ 1 := baseCutoff_unit _

theorem placedCutoff_one (r : ℕ → NNReal) (j : ℕ) :
    placedCutoff r j (cutoffCenter r j) = 1 := by
  simp [placedCutoff,baseCutoff_one]

theorem placedCutoff_smooth (r : ℕ → NNReal) (j : ℕ) : ContDiff ℝ ∞ (placedCutoff r j) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => (x-cutoffCenter r j)/(r j:ℝ)) :=
    (contDiff_id.sub contDiff_const).div_const _
  exact baseCutoff_smooth.comp h

theorem placedCutoff_lipschitz (D : NNReal) (hD : LipschitzWith D baseCutoff)
    (r : ℕ → NNReal) (j : ℕ) : LipschitzWith (D/r j) (placedCutoff r j) := by
  have h : LipschitzWith (r j)⁻¹ (fun x : ℝ => (x-cutoffCenter r j)/(r j:ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_nonneg (NNReal.coe_nonneg _),
      NNReal.coe_inv]
    have ht : x-cutoffCenter r j-(y-cutoffCenter r j) = x-y := by ring
    rw [ht,div_eq_mul_inv,mul_comm]
  simpa only [div_eq_mul_inv] using hD.comp h

theorem placedCutoff_tsupport (r : ℕ → NNReal) (hr : ∀ j, 0 < r j) (j : ℕ) :
    tsupport (placedCutoff r j) ⊆ Set.Icc (cutoffLeft r j) (cutoffLeft r j+2*(r j:ℝ)) := by
  have hr' : (0:ℝ) < r j := by exact_mod_cast hr j
  change closure (Function.support (placedCutoff r j)) ⊆ _
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have H : (x-cutoffCenter r j)/(r j:ℝ) ∈ Set.Icc (-1:ℝ) 1 :=
    baseCutoff_tsupport (subset_tsupport _ (Function.mem_support.mp hx))
  change -1 ≤ (x-cutoffCenter r j)/(r j:ℝ) ∧
    (x-cutoffCenter r j)/(r j:ℝ) ≤ 1 at H
  have h₁ := (le_div_iff₀ hr').mp H.1
  have h₂ := (div_le_iff₀ hr').mp H.2
  change cutoffLeft r j ≤ x ∧ x ≤ cutoffLeft r j+2*(r j:ℝ)
  unfold cutoffCenter at h₁ h₂
  constructor <;> linarith

theorem placedCutoff_zero (r : ℕ → NNReal) (hr : ∀ j, 0 < r j) (j : ℕ) :
    placedCutoff r j 0 = 0 := by
  apply block_zero_outside_tsupport
  intro h
  have H := (placedCutoff_tsupport r hr j h).1
  have hge := cutoffLeft_ge r j
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem placedCutoff_disjoint (r : ℕ → NNReal) (hr : ∀ j, 0 < r j) (i j : ℕ) (hij : i ≠ j) :
    Disjoint (tsupport (placedCutoff r i)) (tsupport (placedCutoff r j)) := by
  have H (i j : ℕ) (hij : i < j) :
      Disjoint (tsupport (placedCutoff r i)) (tsupport (placedCutoff r j)) := by
    rw [Set.disjoint_left]
    intro x hi hj
    have hi' := (placedCutoff_tsupport r hr i hi).2
    have hj' := (placedCutoff_tsupport r hr j hj).1
    have h := cutoffLeft_monotone r (Nat.succ_le_of_lt hij)
    rw [cutoffLeft] at h
    linarith
  rcases lt_or_gt_of_ne hij with h|h
  · exact H i j h
  · exact (H j i h).symm

theorem placedCutoff_locallyFinite (r : ℕ → NNReal) (hr : ∀ j, 0 < r j) :
    LocallyFinite (fun j => tsupport (placedCutoff r j)) := by
  intro x
  refine ⟨Set.Iio (x+1),isOpen_Iio.mem_nhds (by change x < x+1; linarith),?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt x
  apply (Set.finite_lt_nat (N+1)).subset
  intro j hj
  obtain ⟨y,hy,hxy⟩ := hj
  have hL := (placedCutoff_tsupport r hr j hy).1
  have hge := cutoffLeft_ge r j
  change y < x+1 at hxy
  have hcast : (j:ℝ) < (N+1:ℕ) := by push_cast; linarith
  exact_mod_cast hcast

/-- Select actual dilations to realize any positive Lipschitz budgets. -/
theorem exists_placed_cutoffs (b : ℕ → NNReal) (M : ℕ → ℝ)
    (hb : ∀ j, 1 < b j) (hM : ∀ j, 0 ≤ M j) :
    ∃ θ : ℕ → ℝ → ℝ, ∃ c : ℕ → ℝ, ∃ L : ℕ → NNReal,
      (∀ j, ContDiff ℝ ∞ (θ j)) ∧ (∀ j, LipschitzWith (L j) (θ j)) ∧
      (∀ j x, 0 ≤ θ j x ∧ θ j x ≤ 1) ∧
      (∀ j, θ j (c j) = 1) ∧ (∀ j, θ j 0 = 0) ∧
      (∀ j, (L j:ℝ)*M j+(b j:ℝ)⁻¹ ≤ 1) ∧
      LocallyFinite (fun j => tsupport (θ j)) ∧
      ∀ i j, i ≠ j → Disjoint (tsupport (θ i)) (tsupport (θ j)) := by
  obtain ⟨D,hD⟩ := baseCutoff_lipschitz_exists
  have hδ (j : ℕ) : 0 < 1-(b j:ℝ)⁻¹ := by
    have hbj : 1 < (b j:ℝ) := by exact_mod_cast hb j
    have hInv : (b j:ℝ)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hbj
    linarith
  let r (j : ℕ) : NNReal := (1+(D:ℝ)*M j/(1-(b j:ℝ)⁻¹)).toNNReal
  have hR (j : ℕ) : 0 < 1+(D:ℝ)*M j/(1-(b j:ℝ)⁻¹) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg D.coe_nonneg (hM j)) (hδ j).le)
  have hr (j : ℕ) : 0 < r j := by
    have h := hR j
    exact Real.toNNReal_pos.mpr h
  have hrc (j : ℕ) : (r j:ℝ) = 1+(D:ℝ)*M j/(1-(b j:ℝ)⁻¹) :=
    Real.coe_toNNReal _ (hR j).le
  refine ⟨placedCutoff r,cutoffCenter r,fun j => D/r j,placedCutoff_smooth r,
    placedCutoff_lipschitz D hD r,placedCutoff_unit r,placedCutoff_one r,placedCutoff_zero r hr,
    ?_,placedCutoff_locallyFinite r hr,placedCutoff_disjoint r hr⟩
  intro j
  rw [NNReal.coe_div]
  have hr' : 0 < (r j:ℝ) := by exact_mod_cast hr j
  have hδ' := hδ j
  have H : (D:ℝ)*M j ≤ (r j:ℝ)*(1-(b j:ℝ)⁻¹) := by
    rw [hrc j, add_mul, div_mul_cancel₀ _ hδ'.ne']
    linarith
  have h : (D:ℝ)*M j/(r j:ℝ) ≤ 1-(b j:ℝ)⁻¹ := (div_le_iff₀ hr').mpr (by linarith [H])
  rw [div_mul_eq_mul_div]
  linarith

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.cutoffLeft_ge
#print axioms FarmerJohnson.CK.cutoffLeft_monotone
#print axioms FarmerJohnson.CK.placedCutoff_unit
#print axioms FarmerJohnson.CK.placedCutoff_one
#print axioms FarmerJohnson.CK.placedCutoff_smooth
#print axioms FarmerJohnson.CK.placedCutoff_lipschitz
#print axioms FarmerJohnson.CK.placedCutoff_tsupport
#print axioms FarmerJohnson.CK.placedCutoff_zero
#print axioms FarmerJohnson.CK.placedCutoff_disjoint
#print axioms FarmerJohnson.CK.placedCutoff_locallyFinite
#print axioms FarmerJohnson.CK.exists_placed_cutoffs
