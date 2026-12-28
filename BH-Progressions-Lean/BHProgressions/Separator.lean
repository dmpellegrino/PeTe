import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! An explicit base-(m+1) additive encoding of bounded exponent vectors,
and the resulting unique extreme difference on a finite support.
Pellegrino–Teixeira, arXiv:2610.36887 (exposed pair). -/

open scoped BigOperators

namespace BHProgressions.Separator

/-- Integer base-B encoding, with the first coordinate as the least
significant digit. This is defined on all integer vectors. -/
def encode {d : ℕ} (B : ℤ) (a : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, B ^ i.val * a i

/-- Removing the first digit leaves an encoding of the shorter tuple. -/
theorem encode_succ {d : ℕ} (B : ℤ) (a : Fin (d + 1) → ℤ) :
    encode B a = a 0 + B * encode B (fun i : Fin d => a i.succ) := by
  unfold encode
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ']
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- If a and b are valid base-B digits, equality of a+B*u and b+B*v
implies equality of both digits and tails. -/
theorem base_step_injective (B a b u v : ℤ) (hB : 0 < B)
    (ha : 0 ≤ a ∧ a < B) (hb : 0 ≤ b ∧ b < B)
    (h : a + B * u = b + B * v) : a = b ∧ u = v := by
  have huv : u = v := by
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exfalso
      have hstep : u + 1 ≤ v := by omega
      have hm : B * (u + 1) ≤ B * v :=
        mul_le_mul_of_nonneg_left hstep hB.le
      nlinarith [ha.1, ha.2, hb.1, hb.2, h, hm]
    · exact heq
    · exfalso
      have hstep : v + 1 ≤ u := by omega
      have hm : B * (v + 1) ≤ B * u :=
        mul_le_mul_of_nonneg_left hstep hB.le
      nlinarith [ha.1, ha.2, hb.1, hb.2, h, hm]
  constructor
  · rw [huv] at h
    linarith
  · exact huv

/-- The base-B encoding is injective on the box of valid digits. -/
theorem encode_injective_on (B : ℤ) (hB : 0 < B) (d : ℕ) :
    ∀ (a b : Fin d → ℤ),
      (∀ i, 0 ≤ a i ∧ a i < B) →
      (∀ i, 0 ≤ b i ∧ b i < B) →
      encode B a = encode B b → a = b := by
  induction d with
  | zero =>
    intro a b ha hb h
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    intro a b ha hb h
    rw [encode_succ, encode_succ] at h
    obtain ⟨hhead, htail⟩ := base_step_injective B _ _ _ _ hB (ha 0) (hb 0) h
    have ht : (fun i : Fin d => a i.succ) = (fun i : Fin d => b i.succ) :=
      ih _ _ (fun i => ha i.succ) (fun i => hb i.succ) htail
    funext i
    refine Fin.cases ?_ ?_ i
    · exact hhead
    · intro j
      exact congrFun ht j

/-- The actual additive separating functional for exponents in [0,m]^d.
No separation hypothesis is imposed on the support. -/
def separator {d : ℕ} (m : ℕ) : (Fin d → ℤ) →+ ℤ where
  toFun := encode ((m : ℤ) + 1)
  map_zero' := by simp [encode]
  map_add' a b := by simp [encode, mul_add, Finset.sum_add_distrib]

theorem separator_injective_on_box {d : ℕ} (m : ℕ)
    (a b : Fin d → ℤ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (m : ℤ))
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ (m : ℤ))
    (h : separator m a = separator m b) : a = b := by
  have hB : (0 : ℤ) < (m : ℤ) + 1 := by positivity
  apply encode_injective_on ((m : ℤ) + 1) hB d a b
  · intro i
    have hle := (ha i).2
    exact ⟨(ha i).1, by omega⟩
  · intro i
    have hle := (hb i).2
    exact ⟨(hb i).1, by omega⟩
  · exact h

/-- Every finite support in the nonnegative degree-m box containing two
distinct points has two distinct exponent vectors whose difference is
attained by exactly one ordered pair in the support. The extremizers are
chosen by the explicit separator above. -/
theorem exists_unique_extreme_difference {d : ℕ} (m : ℕ)
    (S : Finset (Fin d → ℤ))
    (hbox : ∀ a ∈ S, ∀ i, 0 ≤ a i ∧ a i ≤ (m : ℤ))
    (htwo : ∃ a ∈ S, ∃ b ∈ S, a ≠ b) :
    ∃ lo ∈ S, ∃ hi ∈ S, lo ≠ hi ∧
      ∀ x ∈ S, ∀ y ∈ S, x - y = hi - lo → x = hi ∧ y = lo := by
  classical
  have hS : S.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := htwo
    exact ⟨a, ha⟩
  obtain ⟨lo, hlo, hmin⟩ := S.exists_min_image (separator m) hS
  obtain ⟨hi, hhi, hmax⟩ := S.exists_max_image (separator m) hS
  have hsep : ∀ x ∈ S, ∀ y ∈ S, separator m x = separator m y → x = y := by
    intro x hx y hy hxy
    exact separator_injective_on_box m x y (hbox x hx) (hbox y hy) hxy
  have hdiff : lo ≠ hi := by
    intro heq
    obtain ⟨a, ha, b, hb, hab⟩ := htwo
    have haeq : separator m a = separator m lo := by
      apply le_antisymm
      · simpa only [← heq] using hmax a ha
      · exact hmin a ha
    have hbeq : separator m b = separator m lo := by
      apply le_antisymm
      · simpa only [← heq] using hmax b hb
      · exact hmin b hb
    apply hab
    exact hsep a ha b hb (haeq.trans hbeq.symm)
  refine ⟨lo, hlo, hi, hhi, hdiff, ?_⟩
  intro x hx y hy hxy
  have hmap := congrArg (separator m) hxy
  simp only [map_sub] at hmap
  have hxx : separator m x ≤ separator m hi := hmax x hx
  have hyy : separator m lo ≤ separator m y := hmin y hy
  have heqx : separator m x = separator m hi := by omega
  have heqy : separator m y = separator m lo := by omega
  exact ⟨hsep x hx hi hhi heqx, hsep y hy lo hlo heqy⟩

/-- Cardinality version of the exposed-pair combinatorial assertion. -/
theorem exists_unique_extreme_difference_of_card {d : ℕ} (m : ℕ)
    (S : Finset (Fin d → ℤ))
    (hbox : ∀ a ∈ S, ∀ i, 0 ≤ a i ∧ a i ≤ (m : ℤ))
    (hcard : 1 < S.card) :
    ∃ lo ∈ S, ∃ hi ∈ S, lo ≠ hi ∧
      ∀ x ∈ S, ∀ y ∈ S, x - y = hi - lo → x = hi ∧ y = lo :=
  exists_unique_extreme_difference m S hbox (Finset.one_lt_card.mp hcard)

end BHProgressions.Separator

#print axioms BHProgressions.Separator.encode_succ
#print axioms BHProgressions.Separator.base_step_injective
#print axioms BHProgressions.Separator.encode_injective_on
#print axioms BHProgressions.Separator.separator_injective_on_box
#print axioms BHProgressions.Separator.exists_unique_extreme_difference
#print axioms BHProgressions.Separator.exists_unique_extreme_difference_of_card
