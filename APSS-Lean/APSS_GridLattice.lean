import APSS_GridTruncatedIncrement

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Membership in the mesh of size 1/(2N), written without division. -/
def gridLattice (N : ℕ) (x : ℝ) : Prop :=
  ∃ a : ℤ, (2*(N:ℝ))*x = (a:ℝ)

theorem gridLattice_zero (N : ℕ) : gridLattice N 0 := ⟨0,by simp⟩

theorem gridLattice_abs {N : ℕ} {x : ℝ} (hx : gridLattice N x) :
    gridLattice N |x| := by
  obtain ⟨a,ha⟩ := hx
  refine ⟨|a|,?_⟩
  rw [Int.cast_abs,←ha,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(N:ℝ))]

theorem gridLattice_sub {N : ℕ} {x y : ℝ} (hx : gridLattice N x) (hy : gridLattice N y) :
    gridLattice N (x-y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a-b,by rw [mul_sub,ha,hb,Int.cast_sub]⟩

theorem gridLattice_neg {N : ℕ} {x : ℝ} (hx : gridLattice N x) :
    gridLattice N (-x) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨-a,by rw [mul_neg,ha,Int.cast_neg]⟩

theorem gridLattice_max_zero {N : ℕ} {x : ℝ} (hx : gridLattice N x) :
    gridLattice N (max x 0) := by
  by_cases h : 0 ≤ x
  · rwa [max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h)]
    exact gridLattice_zero N

theorem gridMagnitude_lattice {N d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, gridLattice N (w i)) (r : ℕ) :
    gridLattice N (gridMagnitude w r) := by
  unfold gridMagnitude
  split
  · exact gridLattice_abs (hw _)
  · exact gridLattice_zero N

theorem gridDelta_lattice {N d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, gridLattice N (w i)) (r : ℕ) :
    gridLattice N (gridDelta w r) :=
  gridLattice_sub (gridMagnitude_lattice w hw r) (gridMagnitude_lattice w hw (r+1))

theorem gridTruncation_lattice {N d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, gridLattice N (w i)) (R : ℕ) (i : Fin d) :
    gridLattice N (gridTruncation w R i) := by
  have H := gridLattice_max_zero (gridLattice_sub (gridLattice_abs (hw i)) (gridMagnitude_lattice w hw R))
  unfold gridTruncation gridSign
  split
  · simpa using H
  · simpa using gridLattice_neg H

/-- The 4N+1 possible values of a mesh coordinate in [-1,1]. -/
def gridValue (N : ℕ) (j : Fin (4*N+1)) : ℝ :=
  ((j.val:ℝ)-2*(N:ℝ))/(2*(N:ℝ))

theorem gridValue_exists {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : gridLattice N x) (hb : |x| ≤ 1) :
    ∃ j : Fin (4*N+1), gridValue N j = x := by
  obtain ⟨a,ha⟩ := hx
  have hpos : 0 < 2*(N:ℝ) := by positivity
  have hab : |(a:ℝ)| ≤ 2*(N:ℝ) := by
    rw [←ha,abs_mul,abs_of_nonneg hpos.le]
    calc
      _ ≤ (2*(N:ℝ))*1 := mul_le_mul_of_nonneg_left hb hpos.le
      _ = _ := mul_one _
  obtain ⟨hl,hu⟩ := abs_le.mp hab
  have hl' : -(2*(N:ℤ)) ≤ a := by exact_mod_cast hl
  have hu' : a ≤ 2*(N:ℤ) := by exact_mod_cast hu
  have hnon : 0 ≤ a + 2*(N:ℤ) := by omega
  have hcast := Int.toNat_of_nonneg hnon
  have hlt : (a+2*(N:ℤ)).toNat < 4*N+1 := by omega
  refine ⟨⟨_,hlt⟩,?_⟩
  have hreal : (((a+2*(N:ℤ)).toNat:ℕ):ℝ) = (a:ℝ)+2*(N:ℝ) := by exact_mod_cast hcast
  rw [gridValue,div_eq_iff (ne_of_gt hpos)]
  change (((a+2*(N:ℤ)).toNat:ℕ):ℝ)-2*(N:ℝ) = x*(2*(N:ℝ))
  rw [hreal]
  nlinarith

theorem gridTruncation_value {N d : ℕ} (hN : 0 < N) (w : Fin d → ℝ)
    (hw : ∀ i, gridLattice N (w i)) (hb : ∀ i, |w i| ≤ 1) (R : ℕ) (i : Fin d) :
    ∃ j : Fin (4*N+1), gridValue N j = gridTruncation w R i :=
  gridValue_exists hN (gridTruncation_lattice w hw R i) ((gridTruncation_abs_le w R i).trans (hb i))

/-- A strictly positive adjacent threshold implies exactly r+1 nonzero coordinates. -/
theorem gridTruncation_support_eq {d : ℕ} (w : Fin d → ℝ) (r : ℕ)
    (hδ : 0 < gridDelta w r) :
    (Finset.univ.filter fun i => gridTruncation w (r+1) i ≠ 0) = gridHeadSupport w (r+1) := by
  classical
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra! H
    exact hi (gridTruncation_of_rank_ge w _ _ H)
  · intro hi hz
    have H := gridTruncation_abs_ge_delta w r i hi
    rw [hz,abs_zero] at H
    exact (not_le_of_gt hδ) H

theorem gridTruncation_support_card {d : ℕ} (w : Fin d → ℝ) {r : ℕ}
    (hr : r < d) (hδ : 0 < gridDelta w r) :
    (Finset.univ.filter fun i => gridTruncation w (r+1) i ≠ 0).card = r+1 := by
  classical
  rw [gridTruncation_support_eq w r hδ,gridHeadSupport_card,min_eq_left (by omega)]

#print axioms gridLattice_zero
#print axioms gridLattice_abs
#print axioms gridLattice_sub
#print axioms gridLattice_neg
#print axioms gridLattice_max_zero
#print axioms gridMagnitude_lattice
#print axioms gridDelta_lattice
#print axioms gridTruncation_lattice
#print axioms gridValue_exists
#print axioms gridTruncation_value
#print axioms gridTruncation_support_eq
#print axioms gridTruncation_support_card
end
end APSS
