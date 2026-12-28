import RosWeightedTailReduction
open Finset
namespace RosWeighted
noncomputable section

variable {M J : ℕ} {l : Fin J → ℕ}

def admissibleTargets (b : ℕ) (u : ℝ) : Finset ((j : Fin J) → Finset (Fin (l j))) :=
  open Classical in univ.filter fun A => targetSize A ≤ b ∧ targetDensity A ≤ u

/-- Failure at a fixed row threshold h and hit threshold r=2k. -/
def incidenceFailure (q : (j : Fin J) → Fin M → Fin (l j))
    (p d C : ℝ) (k h : ℕ) : Finset (Fin J → Equiv.Perm (Fin M)) :=
  open Classical in univ.filter fun π =>
    ∃ A : (j : Fin J) → Finset (Fin (l j)),
      targetDensity A ≤ (2*(k:ℝ))^(1-d) ∧
      π ∈ manyRowsEvent (fun j => liftedTarget (q j) (A j)) (2*k) h ∧
      C*((M:ℝ)*targetDensity A/(2*(k:ℝ))^(p+1) +
        (targetSize (tailTarget k A):ℝ)/(2*(k:ℝ))) < h

theorem failure_subset {q : (j : Fin J) → Fin M → Fin (l j)}
    [Nonempty (Fin M)] (hM : 0 < M) (hL : ∑ j, l j ≤ M)
    (p d C : ℝ) (hC : 0 < C) (k h : ℕ) (hk : 0 < k) :
    incidenceFailure q p d C k h ⊆
      (admissibleTargets (l:=l) (min M ⌊2*(k:ℝ)*h/C⌋₊)
          (incidenceU M k h p d C)).biUnion
        (fun A => manyRowsEvent (fun j => liftedTarget (q j) (A j)) k h) := by
  classical
  intro π hπ
  obtain ⟨A,hA,hE,hbad⟩ := (mem_filter.mp hπ).2
  let r : ℝ := 2*(k:ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrp : 0 < r^(p+1) := Real.rpow_pos_of_pos hr _
  have hM' : 0 < (M:ℝ) := by positivity
  have hnon : 0 ≤ targetDensity A := targetDensity_nonneg _
  have hterm1 : 0 ≤ (M:ℝ)*targetDensity A/r^(p+1) := by positivity
  have hterm2 : 0 ≤ (targetSize (tailTarget k A):ℝ)/r := by positivity
  have hb1 : C*((M:ℝ)*targetDensity A/r^(p+1)) ≤ h := by
    have h := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := (M:ℝ)*targetDensity A/r^(p+1)) hterm2) hC.le
    exact h.trans hbad.le
  have hb2 : C*((targetSize (tailTarget k A):ℝ)/r) ≤ h := by
    have h := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (a := (targetSize (tailTarget k A):ℝ)/r) hterm1) hC.le
    exact h.trans hbad.le
  have hdens : targetDensity A ≤ (h:ℝ)*r^(p+1)/(C*M) := by
    apply (le_div_iff₀ (mul_pos hC hM')).2
    have hh := mul_le_mul_of_nonneg_right hb1 hrp.le
    calc
      _ = C*((M:ℝ)*targetDensity A/r^(p+1))*r^(p+1) := by field_simp; ring
      _ ≤ _ := hh
  have hsize : (targetSize (tailTarget k A):ℝ) ≤ r*h/C := by
    apply (le_div_iff₀ hC).2
    have hh := mul_le_mul_of_nonneg_right hb2 hr.le
    calc
      _ = C*((targetSize (tailTarget k A):ℝ)/r)*r := by field_simp; ring
      _ ≤ _ := by simpa [mul_comm] using hh
  apply mem_biUnion.mpr
  refine ⟨tailTarget k A, mem_filter.mpr ⟨mem_univ _, ?_⟩, manyRows_tail q A π k h hE⟩
  constructor
  · exact le_min (targetSize_budget _ M hL) (Nat.le_floor hsize)
  · apply le_min
    · exact (tailTarget_density_le k A).trans hA
    · exact (tailTarget_density_le k A).trans hdens

/-- The failure at fixed (r,h), uniformly over all admissible families of targets. -/
theorem incidenceFailure_mass (q : (j : Fin J) → Fin M → Fin (l j))
    (hM : 0 < M) (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M)
    (hq : ∀ j a, (univ.filter fun s => q j s = a).card = M/l j)
    (hL : ∑ j, l j ≤ M)
    (p d C : ℝ) (hp : 2 < p) (hd0 : 0 < d) (hd1 : d < 1)
    (k h : ℕ) (hk : 0 < k) (hh : 0 < h)
    (hr : 16*(2+p/d) ≤ (2:ℝ)*k)
    (hC : 16*(2+(p-1)/d) ≤ C) (hlog : 4 ≤ d*Real.log (2*(k:ℝ))) :
    RosUnion.mass (incidenceFailure q p d C k h) ≤
      Real.exp (-(d/8)*(2*(k:ℝ))*h*Real.log (2*(k:ℝ))) := by
  classical
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  have hC0 : 0 < C := by
    have : 0 ≤ (p-1)/d := div_nonneg (by linarith) hd0.le
    linarith
  let b := min M ⌊2*(k:ℝ)*h/C⌋₊
  let u := incidenceU M k h p d C
  let S := admissibleTargets (l:=l) b u
  have hu : 0 ≤ u := by dsimp [u,incidenceU]; positivity
  have hb : b ≤ M := min_le_left _ _
  have hbB : (b:ℝ) ≤ 2*(k:ℝ)*h/C :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have hS : ∀ A ∈ S, ∑ j, (A j).card ≤ b :=
    fun A hA => (mem_filter.mp hA).2.1
  have hSU : ∀ A ∈ S, ∑ j, ((A j).card : ℝ)/l j ≤ u :=
    fun A hA => (mem_filter.mp hA).2.2
  have hsub := failure_subset (q:=q) hM hL p d C hC0 k h hk
  have hmass := balanced_targetFamilies_mass hM l hl hd q hq S b k h hk hS hL u hu hSU
  exact (mass_mono hsub).trans (hmass.trans
    (incidence_cut_decay M b k h hb hM hh hk p d C hp hd0 hd1 hr hC hlog hbB))

#print axioms incidenceFailure_mass
end
end RosWeighted
