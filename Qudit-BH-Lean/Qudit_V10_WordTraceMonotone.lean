/- Generic positivity-to-monotonicity bridge for tracial functionals. -/
import Qudit_V10_Lemma51_Stage3
namespace QuditWordCStar
theorem monotone_of_star_mul_nonneg {D : Type*} [Ring D] [StarRing D]
    [PartialOrder D] [StarOrderedRing D] [Module ℝ D]
    (f : D →ₗ[ℝ] ℝ) (hpos : ∀ x, 0 ≤ f (star x*x)) : Monotone f := by
  have hclosure : ∀ p ∈ AddSubmonoid.closure (Set.range (fun T : D => star T*T)),
      0 ≤ f p := by
    intro p hp
    induction hp using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨T,rfl⟩ := hx
      exact hpos T
    | one => simp
    | mul x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
  intro X Y h
  obtain ⟨p,hp,hY⟩ := (StarOrderedRing.le_iff X Y).mp h
  have hs := hclosure p hp
  rw [hY, map_add]
  exact le_add_of_nonneg_right hs
#print axioms monotone_of_star_mul_nonneg
end QuditWordCStar
