import FarmerJohnson.K33Definitions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! Exact finite counts for the random singleton and bit assignment. -/

open scoped BigOperators
namespace FarmerJohnson.K33

abbrev FamilyIndex := Fin 6 × (Fin 6 → Bool)

def baselineEvent (u v : Fin 6) : Finset FamilyIndex :=
  ({u,v} : Finset (Fin 6)) ×ˢ (Finset.univ : Finset (Fin 6 → Bool))

def bitChoices (u v : Fin 6) (i : Fin 6) : Finset Bool :=
  if i = u then {true} else if i = v then {false} else Finset.univ

def goodEvent (u v s0 : Fin 6) : Finset FamilyIndex :=
  ({s0} : Finset (Fin 6)) ×ˢ (Fintype.piFinset (bitChoices u v))

theorem family_card : Fintype.card FamilyIndex = 384 := by
  rw [Fintype.card_prod, Fintype.card_pi_const]
  decide

theorem mem_baselineEvent (u v : Fin 6) (ω : FamilyIndex) :
    ω ∈ baselineEvent u v ↔ ω.1 = u ∨ ω.1 = v := by
  simp [baselineEvent]

theorem bitChoices_mem (u v : Fin 6) (huv : u ≠ v) (b : Fin 6 → Bool) :
    b ∈ Fintype.piFinset (bitChoices u v) ↔ b u = true ∧ b v = false := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    have hu := h u
    have hv := h v
    simpa [bitChoices, huv.symm] using And.intro hu hv
  · rintro ⟨hu,hv⟩ i
    by_cases hi : i = u
    · subst i
      simp [bitChoices, hu]
    · by_cases hj : i = v
      · subst i
        simp [bitChoices, huv.symm, hv]
      · simp [bitChoices, hi, hj]

theorem mem_goodEvent (u v s0 : Fin 6) (huv : u ≠ v) (ω : FamilyIndex) :
    ω ∈ goodEvent u v s0 ↔ ω.1 = s0 ∧ ω.2 u = true ∧ ω.2 v = false := by
  rw [goodEvent, Finset.mem_product, Finset.mem_singleton, bitChoices_mem u v huv]

theorem baseline_card (u v : Fin 6) (huv : u ≠ v) :
    (baselineEvent u v).card = 128 := by
  rw [baselineEvent, Finset.card_product,
    Finset.card_pair huv,
    Finset.card_univ, Fintype.card_pi_const]
  decide

theorem bitChoices_card (u v : Fin 6) (huv : u ≠ v) :
    (Fintype.piFinset (bitChoices u v)).card = 16 := by
  classical
  rw [Fintype.card_piFinset]
  let U : Finset (Fin 6) := Finset.univ.erase u
  have hu : u ∈ (Finset.univ : Finset (Fin 6)) := Finset.mem_univ u
  have hvU : v ∈ U := by simp [U, huv.symm]
  have hprodU : (∏ i ∈ U, (bitChoices u v i).card) =
      (∏ i ∈ U.erase v, (bitChoices u v i).card) := by
    have h := Finset.mul_prod_erase U (fun i => (bitChoices u v i).card) hvU
    simpa [bitChoices, huv.symm] using h.symm
  have hprod : (∏ i : Fin 6, (bitChoices u v i).card) =
      (∏ i ∈ U, (bitChoices u v i).card) := by
    have h := Finset.mul_prod_erase Finset.univ (fun i => (bitChoices u v i).card) hu
    simpa [bitChoices, U] using h.symm
  rw [hprod, hprodU]
  calc
    (∏ i ∈ U.erase v, (bitChoices u v i).card) = ∏ _i ∈ U.erase v, 2 := by
      apply Finset.prod_congr rfl
      intro i hi
      have hin := Finset.mem_of_mem_erase hi
      change i ∈ (Finset.univ : Finset (Fin 6)).erase u at hin
      simp [bitChoices, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp hin).1]
    _ = 16 := by
      rw [Finset.prod_const, Finset.card_erase_of_mem hvU]
      change 2 ^ ((Finset.univ.erase u).card - 1) = 16
      rw [Finset.card_erase_of_mem hu]
      decide

theorem good_card (u v s0 : Fin 6) (huv : u ≠ v) :
    (goodEvent u v s0).card = 16 := by
  rw [goodEvent, Finset.card_product, Finset.card_singleton, bitChoices_card u v huv]

theorem baseline_good_disjoint (u v s0 : Fin 6)
    (huv : u ≠ v) (hsu : s0 ≠ u) (hsv : s0 ≠ v) :
    Disjoint (baselineEvent u v) (goodEvent u v s0) := by
  refine Finset.disjoint_left.mpr ?_
  intro ω hb hg
  have hb' := (mem_baselineEvent u v ω).mp hb
  have hg' := (mem_goodEvent u v s0 huv ω).mp hg
  rcases hb' with h | h
  · exact hsu (hg'.1.symm.trans h)
  · exact hsv (hg'.1.symm.trans h)

theorem family_sum_ge_disjoint (f : FamilyIndex → ℝ) (u v s0 : Fin 6)
    (huv : u ≠ v) (hsu : s0 ≠ u) (hsv : s0 ≠ v) (a b : ℝ)
    (hf : ∀ ω, 0 ≤ f ω)
    (hb : ∀ ω ∈ baselineEvent u v, a ≤ f ω)
    (hg : ∀ ω ∈ goodEvent u v s0, b ≤ f ω) :
    128*a + 16*b ≤ ∑ ω, f ω := by
  classical
  have hdis := baseline_good_disjoint u v s0 huv hsu hsv
  have hb' : (∑ _ω ∈ baselineEvent u v, a) ≤
      ∑ ω ∈ baselineEvent u v, f ω := Finset.sum_le_sum hb
  have hg' : (∑ _ω ∈ goodEvent u v s0, b) ≤
      ∑ ω ∈ goodEvent u v s0, f ω := Finset.sum_le_sum hg
  simp only [Finset.sum_const, nsmul_eq_mul, baseline_card u v huv, good_card u v s0 huv] at hb' hg'
  calc
    128*a + 16*b ≤
        (∑ ω ∈ baselineEvent u v, f ω) + (∑ ω ∈ goodEvent u v s0, f ω) := by
      exact add_le_add hb' hg'
    _ = ∑ ω ∈ baselineEvent u v ∪ goodEvent u v s0, f ω :=
      (Finset.sum_union hdis).symm
    _ ≤ ∑ ω, f ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ω _ _ => hf ω)

theorem same_side_family_lower (f : FamilyIndex → ℝ) (u v s0 : Fin 6)
    (huv : u ≠ v) (hsu : s0 ≠ u) (hsv : s0 ≠ v) (p ε : ℝ)
    (hf : ∀ ω, 0 ≤ f ω)
    (hb : ∀ ω ∈ baselineEvent u v, Real.rpow 2 p ≤ f ω)
    (hg : ∀ ω ∈ goodEvent u v s0, Real.rpow ε p ≤ f ω) :
    (Fintype.card FamilyIndex : ℝ)⁻¹ * ∑ ω, f ω ≥
      Real.rpow 2 p / 3 + Real.rpow ε p / 24 := by
  rw [family_card]
  have h := family_sum_ge_disjoint f u v s0 huv hsu hsv _ _ hf hb hg
  calc
    Real.rpow 2 p / 3 + Real.rpow ε p / 24 =
        (384 : ℝ)⁻¹ * (128 * Real.rpow 2 p + 16 * Real.rpow ε p) := by ring
    _ ≤ (384 : ℝ)⁻¹ * ∑ ω, f ω := mul_le_mul_of_nonneg_left h (by norm_num)

theorem family_average_ge_of_pointwise (f : FamilyIndex → ℝ) (a : ℝ)
    (hf : ∀ ω, a ≤ f ω) :
    a ≤ (Fintype.card FamilyIndex : ℝ)⁻¹ * ∑ ω, f ω := by
  rw [family_card]
  have h : (∑ _ω : FamilyIndex, a) ≤ ∑ ω, f ω :=
    Finset.sum_le_sum (fun ω _ => hf ω)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, family_card] at h
  calc
    a = (384 : ℝ)⁻¹ * (384 * a) := by ring
    _ ≤ (384 : ℝ)⁻¹ * ∑ ω, f ω := mul_le_mul_of_nonneg_left h (by norm_num)

end FarmerJohnson.K33

#print axioms FarmerJohnson.K33.family_card
#print axioms FarmerJohnson.K33.mem_baselineEvent
#print axioms FarmerJohnson.K33.bitChoices_mem
#print axioms FarmerJohnson.K33.mem_goodEvent
#print axioms FarmerJohnson.K33.baseline_card
#print axioms FarmerJohnson.K33.bitChoices_card
#print axioms FarmerJohnson.K33.good_card
#print axioms FarmerJohnson.K33.baseline_good_disjoint
#print axioms FarmerJohnson.K33.family_sum_ge_disjoint
#print axioms FarmerJohnson.K33.same_side_family_lower
#print axioms FarmerJohnson.K33.family_average_ge_of_pointwise
