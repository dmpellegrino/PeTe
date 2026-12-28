import FarmerJohnson.CKExpanderTail
import Mathlib.Data.Finset.Max

/-! Median existence on arbitrary finite fibers, including multiplicity. -/
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

theorem exists_finite_median (g : V → ℝ) (δ : ℝ) :
    ∃ a : ℝ, 2*(upperTail g a δ 0).card ≤ Fintype.card V ∧
      2*(upperTail (fun v => -g v) (-a) δ 0).card ≤ Fintype.card V := by
  classical
  let A : Finset V := Finset.univ.filter (fun v =>
    2*(upperTail (fun w => -g w) (-g v) δ 0).card ≤ Fintype.card V)
  have hA : A.Nonempty := by
    obtain ⟨v,_,hv⟩ := (Finset.univ : Finset V).exists_min_image g Finset.univ_nonempty
    have hzero : upperTail (fun w => -g w) (-g v) δ 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro w hw
      rw [mem_upperTail] at hw
      have hh := hv w (Finset.mem_univ w)
      push_cast at hw
      linarith
    exact ⟨v,by simp [A,hzero]⟩
  obtain ⟨v,hv,hmax⟩ := A.exists_max_image g hA
  let a := g v
  have hlo : 2*(upperTail (fun w => -g w) (-a) δ 0).card ≤ Fintype.card V :=
    (Finset.mem_filter.mp hv).2
  refine ⟨a, ?_, hlo⟩
  by_contra hhi
  let B := upperTail g a δ 0
  have hBcard : Fintype.card V < 2*B.card := Nat.lt_of_not_ge hhi
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w,hw,hwmin⟩ := B.exists_min_image g hB
  have hgt : a < g w := by
    have hh := (mem_upperTail g a δ 0 w).mp hw
    push_cast at hh
    linarith
  have hsub : upperTail (fun u => -g u) (-g w) δ 0 ⊆ Bᶜ := by
    intro u hu
    rw [Finset.mem_compl]
    intro huB
    have hh := hwmin u huB
    rw [mem_upperTail] at hu
    push_cast at hu
    linarith
  have hc := Finset.card_le_card hsub
  rw [Finset.card_compl] at hc
  have hcard : 2*(upperTail (fun u => -g u) (-g w) δ 0).card ≤ Fintype.card V := by omega
  have hwA : w ∈ A := by simp [A,hcard]
  have H := hmax w hwA
  exact (not_lt_of_ge H) hgt

/-- Manuscript's absolute geometric tail bound, with the median chosen
rather than supplied as a hypothesis. -/
theorem exists_median_absTail_probability (adj : V → V → Prop) (g : V → ℝ)
    (δ q : ℝ) (hδ : 0 ≤ δ) (hq : 0 < q)
    (hg : ∀ v w, adj v w → |g v-g w| ≤ δ)
    (hexp : ∀ A : Finset V, 2*A.card ≤ Fintype.card V →
      q*(A.card:ℝ) ≤ ((closedNbrs adj A).card:ℝ)) :
    ∃ a : ℝ, ∀ k : ℕ,
      ((absTail g a δ k).card:ℝ)/(Fintype.card V:ℝ) ≤ (q^k)⁻¹ := by
  obtain ⟨a,hplus,hminus⟩ := exists_finite_median g δ
  exact ⟨a,fun k => absTail_probability adj g a δ q hδ hq hg hexp hplus hminus k⟩

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.exists_finite_median
#print axioms FarmerJohnson.CK.exists_median_absTail_probability
