import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
open MeasureTheory
namespace TypicalBH.Packing
open Real
theorem greedySharp {G : Type*} [CommGroup G] [MeasurableSpace G] [MeasurableMul G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (B : Set G) (hs : ∀ x, x ∉ B → x⁻¹ ∉ B)
    {L : ℝ} (hb : ν.real B ≤ exp (-L)) :
    ∃ z : Fin ⌈exp L⌉₊ → G, ∀ i j, i ≠ j → z i / z j ∉ B := by
  suffices ∀ k : ℕ, k ≤ ⌈exp L⌉₊ → ∃ z : Fin k → G, ∀ i j, i ≠ j → z i / z j ∉ B from
    this _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun _ => 1, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    obtain ⟨z,hz⟩ := ih (by omega)
    let F := fun i : Fin k => (fun x => (z i)⁻¹ * x) ⁻¹' B
    have hf (i : Fin k) : ν.real (F i) = ν.real B := by
      simp only [F, Measure.real, measure_preimage_mul]
    have hlt : ν.real (⋃ i, F i) < 1 := by
      apply lt_of_le_of_lt (measureReal_iUnion_fintype_le F)
      simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        _ ≤ (k : ℝ) * exp (-L) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ < exp L * exp (-L) := mul_lt_mul_of_pos_right (Nat.lt_ceil.mp hk) (exp_pos _)
        _ ≤ 1 := by rw [← exp_add, exp_le_one_iff]; linarith
    obtain ⟨x,hx⟩ : ∃ x, x ∉ ⋃ i, F i := by
      by_contra! h
      rw [Set.eq_univ_of_forall h] at hlt
      simp [Measure.real] at hlt
    have hxz (i : Fin k) : x / z i ∉ B := by
      rw [div_eq_mul_inv, mul_comm]
      exact fun h => hx (Set.mem_iUnion.mpr ⟨i,h⟩)
    refine ⟨Fin.cons x z, ?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · rename_i j; intro _; simpa using hxz j
    · rename_i i; intro _; simpa using hs _ (hxz i)
    · rename_i i j; intro h; simpa using hz i j (fun hij => h (congrArg Fin.succ hij))
#print axioms greedySharp

theorem greedy {G : Type*} [CommGroup G] [MeasurableSpace G] [MeasurableMul G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (B : Set G) (hs : ∀ x, x ∉ B → x⁻¹ ∉ B)
    {L : ℝ} (hL : 0 ≤ L) (hb : ν.real B ≤ exp (-2*L)) :
    ∃ z : Fin ⌈exp L⌉₊ → G, ∀ i j, i ≠ j → z i / z j ∉ B := by
  exact greedySharp ν B hs (hb.trans (exp_le_exp.mpr (by linarith)))
#print axioms greedy
end TypicalBH.Packing

