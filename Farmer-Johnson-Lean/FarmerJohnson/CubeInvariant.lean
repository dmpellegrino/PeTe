import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Translation-invariant Hamming-cube tests. The Hilbert-valued
quadratic estimate is proved via commuting coordinate flips and the
four-point Hilbert identity, without introducing Walsh expansions. -/

noncomputable section
open scoped BigOperators

namespace FarmerJohnson.CubeInvariant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem quadrilateral_sq (a b c d : H) :
    ‖a-d‖^2 + ‖b-c‖^2 ≤ ‖a-b‖^2 + ‖a-c‖^2 + ‖b-d‖^2 + ‖c-d‖^2 := by
  have h := sq_nonneg ‖a+d-(b+c)‖
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left, inner_add_right] at h ⊢
  rw [real_inner_comm b d, real_inner_comm c d] at h
  linarith

variable {α : Type*} [Fintype α]

/-- Unnormalized quadratic energy across an involutive permutation. -/
def energy (F : α → H) (e : Equiv.Perm α) : ℝ :=
  ∑ v, ‖F v-F (e v)‖^2

/-- The energy for the composition of two commuting involutions is at
most the sum of their individual energies. -/
theorem energy_comp_le (F : α → H) (e t : Equiv.Perm α)
    (he : ∀ v, e (e v) = v) (hcomm : ∀ v, e (t v) = t (e v)) :
    energy F (e.trans t) ≤ energy F e + energy F t := by
  have hpt := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    quadrilateral_sq (F v) (F (e v)) (F (t v)) (F (t (e v))))
  simp only [Finset.sum_add_distrib] at hpt
  have h₁ : (∑ v, ‖F (e v)-F (t v)‖^2) = energy F (e.trans t) := by
    unfold energy
    calc
      _ = ∑ v, (fun u => ‖F u-F (t (e u))‖^2) (e v) := by
        apply Finset.sum_congr rfl
        intro v hv
        change ‖F (e v)-F (t v)‖^2 = ‖F (e v)-F (t (e (e v)))‖^2
        rw [he]
      _ = _ := Equiv.sum_comp e (fun u => ‖F u-F (t (e u))‖^2)
  have h₂ : (∑ v, ‖F (e v)-F (t (e v))‖^2) = energy F t :=
    Equiv.sum_comp e (fun u => ‖F u-F (t u)‖^2)
  have h₃ : (∑ v, ‖F (t v)-F (t (e v))‖^2) = energy F e := by
    unfold energy
    calc
      _ = ∑ v, (fun u => ‖F u-F (e u)‖^2) (t v) := by
        apply Finset.sum_congr rfl
        intro v hv
        change ‖F (t v)-F (t (e v))‖^2 = ‖F (t v)-F (e (t v))‖^2
        rw [hcomm]
      _ = _ := Equiv.sum_comp t (fun u => ‖F u-F (e u)‖^2)
  rw [h₁,h₂,h₃] at hpt
  change energy F (e.trans t) + energy F (e.trans t) ≤
    energy F e+energy F t+energy F t+energy F e at hpt
  linarith

variable {ι : Type*} [DecidableEq ι]

abbrev Cube (ι : Type*) := ι → Bool

def flip (s : Finset ι) (v : Cube ι) : Cube ι :=
  fun i => if i ∈ s then !v i else v i

theorem flip_involutive (s : Finset ι) (v : Cube ι) : flip s (flip s v) = v := by
  funext i
  by_cases hi : i ∈ s <;> simp [flip, hi]

theorem flip_comm (s t : Finset ι) (v : Cube ι) :
    flip s (flip t v) = flip t (flip s v) := by
  funext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [flip, hs, ht]

def flipEquiv (s : Finset ι) : Equiv.Perm (Cube ι) where
  toFun := flip s
  invFun := flip s
  left_inv := flip_involutive s
  right_inv := flip_involutive s

theorem flip_insert (s : Finset ι) (i : ι) (hi : i ∉ s) (v : Cube ι) :
    flip (insert i s) v = flip s (flip {i} v) := by
  funext j
  by_cases hji : j=i
  · subst j
    simp [flip, hi]
  · by_cases hjs : j ∈ s <;> simp [flip, hji, hjs]

@[simp] theorem flip_empty (v : Cube ι) : flip ∅ v = v := by
  funext i
  simp [flip]

variable [Fintype ι]

/-- The manuscript's squared Walsh-energy inequality in an equivalent
counting normalization. -/
theorem cube_energy_le_singletons (F : Cube ι → H) (s : Finset ι) :
    energy F (flipEquiv s) ≤ ∑ i ∈ s, energy F (flipEquiv {i}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [energy, flipEquiv]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hEq : (flipEquiv (insert i s)) = (flipEquiv {i}).trans (flipEquiv s) := by
      ext v j
      exact congrFun (flip_insert s i hi v) j
    rw [hEq]
    exact (energy_comp_le F (flipEquiv {i}) (flipEquiv s)
      (flip_involutive {i}) (flip_comm {i} s)).trans (add_le_add le_rfl ih)

/-- Counting Hamming distance, with every changed bit of weight one. -/
def hammingDist (v w : Cube ι) : ℝ :=
  ∑ i, if v i = w i then 0 else 1

theorem hammingDist_flip (v : Cube ι) (s : Finset ι) :
    hammingDist v (flip s v) = (s.card:ℝ) := by
  unfold hammingDist
  calc
    _ = ∑ i, if i ∈ s then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hs : i ∈ s <;> cases hv : v i <;> simp [flip, hs, hv]
    _ = _ := by simp

/-- A global Lipschitz bound implies the article's quadratic estimate
on every translated pair family. -/
theorem cube_energy_le_card (F : Cube ι → H) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ v w, ‖F v-F w‖ ≤ L*hammingDist v w) (s : Finset ι) :
    energy F (flipEquiv s) ≤ (Fintype.card (Cube ι):ℝ)*(s.card:ℝ)*L^2 := by
  have hedge : ∀ i : ι, energy F (flipEquiv {i}) ≤
      (Fintype.card (Cube ι):ℝ)*L^2 := by
    intro i
    unfold energy
    calc
      _ ≤ ∑ v : Cube ι, L^2 := by
        apply Finset.sum_le_sum
        intro v hv
        have h := hF v (flip {i} v)
        rw [hammingDist_flip, Finset.card_singleton, Nat.cast_one, mul_one] at h
        change ‖F v-F (flip {i} v)‖^2 ≤ L^2
        nlinarith [mul_nonneg (sub_nonneg.mpr h)
          (add_nonneg (norm_nonneg (F v-F (flip {i} v))) hL)]
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ ∑ i ∈ s, energy F (flipEquiv {i}) := cube_energy_le_singletons F s
    _ ≤ ∑ _i ∈ s, (Fintype.card (Cube ι):ℝ)*L^2 :=
      Finset.sum_le_sum (fun i _ => hedge i)
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The first-moment estimate on each translated pair family. The
unnormalized version avoids any need for probability infrastructure. -/
theorem cube_first_moment_le (F : Cube ι → H) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ v w, ‖F v-F w‖ ≤ L*hammingDist v w) (s : Finset ι) :
    (∑ v : Cube ι, ‖F v-F (flip s v)‖) ≤
      (Fintype.card (Cube ι):ℝ) * Real.sqrt (s.card:ℝ) * L := by
  let n : ℝ := Fintype.card (Cube ι)
  let A : ℝ := ∑ v : Cube ι, ‖F v-F (flip s v)‖
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hCS : A^2 ≤ n*energy F (flipEquiv s) := by
    simpa [A,n,energy,flipEquiv,nsmul_eq_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Cube ι => (1:ℝ))
        (fun v : Cube ι => ‖F v-F (flip s v)‖))
  have hsq : A^2 ≤ (n*Real.sqrt (s.card:ℝ)*L)^2 := by
    calc
      _ ≤ n*energy F (flipEquiv s) := hCS
      _ ≤ n*(n*(s.card:ℝ)*L^2) :=
        mul_le_mul_of_nonneg_left (cube_energy_le_card F L hL hF s) hn
      _ = _ := by
        rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (s.card:ℝ))]
        ring
  have hB : 0 ≤ n*Real.sqrt (s.card:ℝ)*L := mul_nonneg (mul_nonneg hn (Real.sqrt_nonneg _)) hL
  change A ≤ n*Real.sqrt (s.card:ℝ)*L
  by_contra! hlt
  have hmul := mul_pos (sub_pos.mpr hlt)
    (show 0 < A+n*Real.sqrt (s.card:ℝ)*L by linarith)
  nlinarith

end FarmerJohnson.CubeInvariant
end

#print axioms FarmerJohnson.CubeInvariant.quadrilateral_sq
#print axioms FarmerJohnson.CubeInvariant.energy_comp_le
#print axioms FarmerJohnson.CubeInvariant.cube_energy_le_singletons

#print axioms FarmerJohnson.CubeInvariant.hammingDist_flip
#print axioms FarmerJohnson.CubeInvariant.cube_energy_le_card
#print axioms FarmerJohnson.CubeInvariant.cube_first_moment_le
