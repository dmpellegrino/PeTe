import Ratios
namespace TypicalBH.Radial
open TypicalBH.Torus MeasureTheory Metric
variable {n m : ℕ} {Λ : Finset (Fin n → ℕ)}

theorem singletonRatio (hm : 0 < m) (hΛ : Λ.card = 1) (a : S (Coeff Λ)) :
    sphereRatio m a = 1 := by
  have ha : energy (coeffs a.val) = 1 := by
    rw [coeff_energy, mem_sphere_zero_iff_norm.mp a.property, one_pow]
  apply le_antisymm (ratioAtMostTwo hm (by omega : Λ.card ≤ 2) (coeffs a.val))
  simpa [hΛ, sphereRatio] using ratioLower hm (coeffs a.val) ha

theorem singletonTail (hm : 0 < m) (hΛ : Λ.card = 1) {ε : ℝ} (he : ε < 1) :
    sphereTail Λ m ε = 1 := by
  have hne : Λ.Nonempty := Finset.card_pos.mp (by omega)
  let _ : Nonempty ↥Λ := hne.to_subtype
  have hs : {a : S (Coeff Λ) | ε < sphereRatio m a} = Set.univ :=
    Set.eq_univ_of_forall fun a => he.trans_eq (singletonRatio hm hΛ a).symm
  unfold sphereTail Measure.real
  rw [hs, ← gaussian_direction, Measure.map_apply measurable_direction MeasurableSet.univ,
    Set.preimage_univ, measure_univ, ENNReal.toReal_one]

#print axioms singletonRatio
#print axioms singletonTail
end TypicalBH.Radial

