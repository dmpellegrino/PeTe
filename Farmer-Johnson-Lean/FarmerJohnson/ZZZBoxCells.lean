import FarmerJohnson.ZZBoxContinuous
import FarmerJohnson.BoxSegments
import Mathlib.Algebra.Order.Floor.Semiring

/-! The half-open unit cells in the lattice box, their exact disjoint
partitions, and the geometric error from rounding down. -/
noncomputable section
open scoped BigOperators ENNReal
open Set MeasureTheory

namespace FarmerJohnson.BoxCells
open LatticeVector BoxGradient BoxDualNorm BoxSegments
variable (d L h : ℕ) (q : ℝ≥0∞) [Fact (1≤q)]

abbrev E := Vec q (Fin d)

def gridPoint (a : Fin d → ℕ) : E d q := vec q (fun j => (a j:ℝ))

def cell (a : Fin d → ℕ) : Set (E d q) :=
  {z | ∀ j, (a j:ℝ) ≤ z j ∧ z j < (a j:ℝ)+1}

def box : Set (E d q) := {z | ∀ j, 0≤z j ∧ z j<(L:ℝ)}

def strip (i : Fin d) : Set (E d q) :=
  {z | z∈box d L q ∧ z i<((L-h:ℕ):ℝ)}

theorem strip_translate_subset (i : Fin d) (t : ℝ) (ht : 0≤t) (ht' : t≤h)
    (hh : h≤L) :
    (fun x : E d q => x+t • coordinate q i) '' strip d L h q i ⊆ box d L q := by
  rintro z ⟨x,hx,rfl⟩
  intro j
  have hxj := hx.1 j
  change 0≤x j+t*(if j=i then (1:ℝ) else 0) ∧
    x j+t*(if j=i then (1:ℝ) else 0)<L
  by_cases hj : j=i
  · subst j
    have hx' := hx.2
    rw [Nat.cast_sub hh] at hx'
    simp only [if_pos rfl,if_true,mul_one]
    rcases hxj with ⟨h0,hL⟩
    constructor <;> linarith
  · simp [hj,hxj]

theorem cell_start_injective (i : Fin d) :
    Function.Injective (start d L h i) := by
  intro a b hab
  apply Prod.ext
  · apply Fin.ext
    simpa [start] using congrFun hab i
  · funext j
    apply Fin.ext
    simpa [start,j.property] using congrFun hab j.val

omit [Fact (1≤q)] in
theorem floor_eq_cell (a : Fin d → ℕ) (z : E d q) (hz : z∈cell d q a) :
    (fun j => ⌊z j⌋₊)=a := by
  funext j
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg (a j)).trans (hz j).1)).mpr (hz j)

omit [Fact (1≤q)] in
theorem cells_disjoint (a b : Fin d → ℕ) (hab : a≠b) :
    Disjoint (cell d q a) (cell d q b) := by
  rw [Set.disjoint_left]
  intro z ha hb
  exact hab ((floor_eq_cell d q a z ha).symm.trans (floor_eq_cell d q b z hb))

omit [Fact (1≤q)] in
theorem box_partition :
    box d L q = ⋃ a : Fin d → Fin L, cell d q (fun j => (a j).val) := by
  ext z
  constructor
  · intro hz
    let a (j : Fin d) : Fin L :=
      ⟨⌊z j⌋₊, (Nat.floor_lt (hz j).1).mpr (hz j).2⟩
    apply Set.mem_iUnion.mpr
    refine ⟨a, ?_⟩
    intro j
    exact ⟨Nat.floor_le (hz j).1, Nat.lt_floor_add_one _⟩
  · intro hz
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hz
    intro j
    have h1 := ha j
    have h2 : ((a j).val:ℝ)+1 ≤ L := by exact_mod_cast (a j).isLt
    exact ⟨(Nat.cast_nonneg _).trans h1.1, h1.2.trans_le h2⟩

omit [Fact (1≤q)] in
theorem strip_partition (i : Fin d) :
    strip d L h q i = ⋃ a : Starts d L h i, cell d q (start d L h i a) := by
  ext z
  constructor
  · intro hz
    let a : Starts d L h i :=
      (⟨⌊z i⌋₊, (Nat.floor_lt (hz.1 i).1).mpr hz.2⟩,
        fun j => ⟨⌊z j.val⌋₊, (Nat.floor_lt (hz.1 j.val).1).mpr (hz.1 j.val).2⟩)
    apply Set.mem_iUnion.mpr
    refine ⟨a, ?_⟩
    intro j
    have he : start d L h i a j = ⌊z j⌋₊ := by
      by_cases hj : j=i
      · subst j; simp [start,a]
      · simp [start,a,hj]
    rw [he]
    exact ⟨Nat.floor_le (hz.1 j).1,Nat.lt_floor_add_one _⟩
  · intro hz
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hz
    constructor
    · intro j
      have h1 := ha j
      have h2 : (start d L h i a j:ℝ)+1≤L := by
        exact_mod_cast start_bound d L h i a j
      exact ⟨(Nat.cast_nonneg _).trans h1.1,h1.2.trans_le h2⟩
    · have h1 := (ha i).2
      have h2 : (start d L h i a i:ℝ)+1 ≤ ((L-h:ℕ):ℝ) := by
        simp [start]
        exact_mod_cast a.1.isLt
      exact h1.trans_le h2

def roundingError : ℝ := if q=∞ then 1 else (d:ℝ)^(1/q.toReal)

theorem cell_rounding_bound [Nonempty (Fin d)] (a : Fin d → ℕ) (z : E d q)
    (hz : z∈cell d q a) : dist z (gridPoint d q a) ≤ roundingError d q := by
  rw [dist_eq_norm]
  have H := norm_floor_bound q (z-gridPoint d q a) (fun j => by
    change |z j-(a j:ℝ)|≤1
    rw [abs_of_nonneg (sub_nonneg.mpr (hz j).1)]
    linarith [(hz j).2])
  simpa [roundingError] using H

/-- Actual error for replacing the continuous increment by its integer
parallel segment. Translation by h eᵢ is isometric in the same norm. -/
theorem cell_increment_error [Nonempty (Fin d)] (g : E d q → ℝ) (hg : LipschitzWith 1 g)
    (i : Fin d) (a : Starts d L h i) (z : E d q) (hz : z∈cell d q (start d L h i a)) :
    |g (finishPoint d L h q i a)-g (startPoint d L h q i a)| ≤
      |BoxTelescoping.diff g (coordinate q i) h z| + 2*roundingError d q := by
  have h1 : dist z (startPoint d L h q i a) ≤ roundingError d q :=
    cell_rounding_bound d q _ z hz
  have he : finishPoint d L h q i a = startPoint d L h q i a+(h:ℝ) • coordinate q i := by
    ext j
    change (finish d L h i a j:ℝ) = (start d L h i a j:ℝ)+(h:ℝ)*(if j=i then 1 else 0)
    unfold finish
    by_cases hj : j=i <;> simp [hj]
  have h2 : dist (finishPoint d L h q i a) (z+(h:ℝ) • coordinate q i) ≤ roundingError d q := by
    rw [he, dist_add_right, dist_comm]
    exact h1
  have ha := hg.dist_le_mul (finishPoint d L h q i a) (z+(h:ℝ) • coordinate q i)
  have hb := hg.dist_le_mul z (startPoint d L h q i a)
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at ha hb
  unfold BoxTelescoping.diff
  calc
    _ = |(g (finishPoint d L h q i a)-g (z+(h:ℝ) • coordinate q i))+
       (g (z+(h:ℝ) • coordinate q i)-g z)+(g z-g (startPoint d L h q i a))| := by congr 1; ring
    _ ≤ _ := by
      have H := (abs_add_le ((g (finishPoint d L h q i a)-g (z+(h:ℝ) • coordinate q i))+
       (g (z+(h:ℝ) • coordinate q i)-g z)) (g z-g (startPoint d L h q i a))).trans
        (add_le_add_right (abs_add_le _ _) _)
      linarith [ha.trans h2,hb.trans h1]

end FarmerJohnson.BoxCells

#print axioms FarmerJohnson.BoxCells.strip_translate_subset
#print axioms FarmerJohnson.BoxCells.cells_disjoint
#print axioms FarmerJohnson.BoxCells.box_partition
#print axioms FarmerJohnson.BoxCells.strip_partition
#print axioms FarmerJohnson.BoxCells.cell_increment_error
