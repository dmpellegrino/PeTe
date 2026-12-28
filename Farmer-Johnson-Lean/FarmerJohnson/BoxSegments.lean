import FarmerJohnson.ZZZZLatticeVector

/-! Exact finite counting and geometry of parallel coordinate tests
in an integer ℓq box. -/
noncomputable section
open scoped BigOperators ENNReal

namespace FarmerJohnson.BoxSegments
open LatticeVector

variable (d L h : ℕ)

abbrev Starts (i : Fin d) := Fin (L-h) × ({j : Fin d // j≠i} → Fin L)

def start (i : Fin d) (a : Starts d L h i) (j : Fin d) : ℕ :=
  if hj : j=i then a.1.val else (a.2 ⟨j,hj⟩).val

def finish (i : Fin d) (a : Starts d L h i) (j : Fin d) : ℕ :=
  start d L h i a j + if j=i then h else 0

theorem start_bound (i : Fin d) (a : Starts d L h i) (j : Fin d) :
    start d L h i a j < L := by
  unfold start
  split
  · have hh := a.1.isLt
    omega
  · exact (a.2 _).isLt

theorem finish_bound (i : Fin d) (a : Starts d L h i) (j : Fin d) :
    finish d L h i a j ≤ L := by
  unfold finish start
  by_cases hj : j=i
  · simp [hj]
    have hh := a.1.isLt
    omega
  · simp [hj]

theorem coordinate_card (i : Fin d) : Fintype.card {j : Fin d // j≠i} = d-1 := by
  rw [Fintype.card_subtype_compl (fun j : Fin d => j=i)]
  simp

theorem starts_card (i : Fin d) : Fintype.card (Starts d L h i) = (L-h)*L^(d-1) := by
  simp [Starts, coordinate_card d i]

def mass : ℝ := (L:ℝ)^(- (d:ℝ))

/-- Total weight per direction is exactly λ=1-h/L. -/
theorem direction_mass (hL : 0<L) (hh : h≤L) (i : Fin d) :
    ∑ _ : Starts d L h i, mass d L = 1-(h:ℝ)/L := by
  have hd : d-1+1=d := by have hi := i.isLt; omega
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  unfold mass
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  simp only [Finset.sum_const, Finset.card_univ, starts_card d L h i, nsmul_eq_mul]
  push_cast [Nat.cast_sub hh]
  rw [← hd, pow_succ]
  field_simp [ne_of_gt hL']
  ring

/-- All direction/start pairs. -/
abbrev Tests := Sigma fun i : Fin d => Starts d L h i

theorem total_mass (hL : 0<L) (hh : h≤L) :
    ∑ _ : Tests d L h, mass d L = (d:ℝ)*(1-(h:ℝ)/L) := by
  rw [Fintype.sum_sigma]
  simp_rw [direction_mass d L h hL hh]
  simp
  ring

variable (q : ℝ≥0∞) [Fact (1≤q)]

def startPoint (i : Fin d) (a : Starts d L h i) : Vec q (Fin d) :=
  vec q (fun j => (start d L h i a j:ℝ))

def finishPoint (i : Fin d) (a : Starts d L h i) : Vec q (Fin d) :=
  vec q (fun j => (finish d L h i a j:ℝ))

/-- Every tested increment is exactly h times the corresponding
standard coordinate vector. -/
theorem point_difference (i : Fin d) (a : Starts d L h i) :
    finishPoint d L h q i a-startPoint d L h q i a =
      vec q (fun j => if j=i then (h:ℝ) else 0) := by
  ext j
  change (finish d L h i a j:ℝ)-(start d L h i a j:ℝ)=_
  unfold finish
  change (↑(start d L h i a j + if j=i then h else 0):ℝ)-(start d L h i a j:ℝ)=if j=i then (h:ℝ) else 0
  by_cases hj : j=i <;> simp [hj]

end FarmerJohnson.BoxSegments

#print axioms FarmerJohnson.BoxSegments.finish_bound
#print axioms FarmerJohnson.BoxSegments.starts_card
#print axioms FarmerJohnson.BoxSegments.direction_mass
#print axioms FarmerJohnson.BoxSegments.total_mass
#print axioms FarmerJohnson.BoxSegments.point_difference
