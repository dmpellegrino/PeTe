import Ratios
namespace TypicalBH.Radial
open MeasureTheory TypicalBH.Torus Finset
open scoped InnerProductSpace
noncomputable section
variable {n : ℕ} {Λ : Finset (Fin n → ℕ)}

theorem splitA (p q : ↥Λ) (hpq : p ≠ q) :
    ∃ Γ : Finset (Fin n → ℕ), (Γ.card : ℝ) = (Λ.card : ℝ) - 2 ∧
    ∃ (f : (ℂ × ℂ) × Coeff Γ → Coeff Λ) (g : Coeff Λ → Coeff Γ)
      (h : ℂ × ℂ → T n → ℂ),
      Measurable f ∧ (∀ x, f x p = x.1.1) ∧ (∀ x, f x q = x.1.2) ∧
      (∀ u b z, poly Λ (coeffs (f (u,b))) z = h u z + poly Γ (coeffs b) z) ∧
      (∀ x t, inner ℝ (f x) t = inner ℝ x.1.1 (t p) + inner ℝ x.1.2 (t q) +
        inner ℝ x.2 (g t)) ∧
      (∀ t : Coeff Λ, ‖t‖^2 = ‖t p‖^2 + ‖t q‖^2 + ‖g t‖^2) := by
  let Γ := (Λ.erase p.val).erase q.val
  have mem (i : ↥Λ) : i.val ∈ Γ ↔ i ≠ p ∧ i ≠ q := by
    simp only [Γ, mem_erase, i.property, true_and, Ne, Subtype.val_inj, and_comm]
  let e : ↥Γ → ↥Λ := fun i => ⟨i.val, (mem_erase.mp (mem_erase.mp i.property).2).2⟩
  have cp : q.val ∈ Λ.erase p.val := mem_erase.mpr
    ⟨fun h => hpq (Subtype.ext h.symm), q.property⟩
  have hc : Γ.card + 2 = Λ.card := by
    have h1 := card_erase_add_one p.property
    have h2 := card_erase_add_one cp
    unfold Γ
    omega
  have splitSum {A : Type} [AddCommMonoid A] (F : ↥Λ → A) :
      ∑ i, F i = F p + F q + ∑ j : ↥Γ, F (e j) := by
    let U := ((univ : Finset ↥Λ).erase p).erase q
    have he : ∑ j : ↥Γ, F (e j) = ∑ i ∈ U, F i := by
      refine sum_bij (fun j _ => e j) ?_ ?_ ?_ (by intros; rfl)
      · intro j _
        have hj := (mem (e j)).mp j.property
        exact mem_erase.mpr ⟨hj.2, mem_erase.mpr ⟨hj.1, mem_univ _⟩⟩
      · intro i _ j _ h
        exact Subtype.ext (congrArg (fun a : ↥Λ => a.val) h)
      · intro i hi
        have hi' := mem_erase.mp hi
        exact ⟨⟨i.val, (mem i).mpr ⟨(mem_erase.mp hi'.2).1, hi'.1⟩⟩, mem_univ _, rfl⟩
    rw [he, add_assoc, add_sum_erase _ F (mem_erase.mpr ⟨hpq.symm, mem_univ _⟩),
      add_sum_erase _ F (mem_univ _)]
  let f : (ℂ × ℂ) × Coeff Γ → Coeff Λ := fun x => WithLp.toLp 2 fun i : ↥Λ =>
    if i = p then x.1.1 else if i = q then x.1.2 else
      if hi : i.val ∈ Γ then x.2 ⟨i.val, hi⟩ else 0
  let g : Coeff Λ → Coeff Γ := fun t => WithLp.toLp 2 fun i => t (e i)
  let h : ℂ × ℂ → T n → ℂ := fun u z =>
    u.1 * ∏ j, (z j : ℂ)^p.val j + u.2 * ∏ j, (z j : ℂ)^q.val j
  have fp (x) : f x p = x.1.1 := by simp [f]
  have fq (x) : f x q = x.1.2 := by simp [f, hpq.symm]
  have fe (x) (i : ↥Γ) : f x (e i) = x.2 i := by
    have hi := (mem (e i)).mp i.property
    simp [f, hi.1, hi.2, show (e i).val ∈ Γ from i.property]
    <;> rfl
  refine ⟨Γ, ?_, f, g, h, ?_, fp, fq, ?_, ?_, ?_⟩
  · rw [← hc]; push_cast; ring
  · apply Continuous.measurable
    apply (PiLp.continuous_toLp 2 (fun _ : ↥Λ => ℂ)).comp
    apply continuous_pi
    intro i
    split_ifs <;> fun_prop
  · intro u b z
    unfold poly coeffs
    rw [splitSum, fp, fq]
    simp only [fe]
    rfl
  · intro x t
    rw [PiLp.inner_apply, PiLp.inner_apply, splitSum, fp, fq]
    simp only [fe]
    rfl
  · intro t
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, splitSum]
#print axioms splitA
end
end TypicalBH.Radial

