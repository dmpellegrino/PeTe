import RosIndependentTransferCore
import Mathlib.Analysis.Complex.Basic
open scoped BigOperators
namespace RosIndependentTransferCore
noncomputable section

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
variable {n : ℕ}

/-- Coefficient map of a finite family of vectors. -/
def coefficientMap (f : Fin n → E) : (Fin n → K) →ₗ[K] E where
  toFun x := ∑ i, x i • f i
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

theorem coefficientMap_apply (f : Fin n → E) (x : Fin n → K) :
    coefficientMap f x = ∑ i, x i • f i := rfl

theorem coefficientMap_range (f : Fin n → E) :
    LinearMap.range (coefficientMap (K:=K) f) = Submodule.span K (Set.range f) := by
  classical
  apply le_antisymm
  · intro y hy
    obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hy
    rw [coefficientMap_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro y ⟨i,rfl⟩
    refine LinearMap.mem_range.mpr ⟨Pi.single i 1,?_⟩
    rw [coefficientMap_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_apply, hj]
    · simp

/-- A two-sided norm comparison on combinations gives a linear equivalence
with the actual span, including normalization of the comparison constant. -/
theorem normalized_span_equivalence (f : Fin n → E) (u : (Fin n → K) → ℝ)
    (a L : ℝ) (ha : 0 < a) (hzero : ∀ x, u x ≤ 0 → x = 0)
    (h : ∀ x, a*u x ≤ ‖∑ i, x i • f i‖ ∧ ‖∑ i, x i • f i‖ ≤ a*L*u x) :
    ∃ U : (Fin n → K) ≃ₗ[K] Submodule.span K (Set.range f),
      ∀ x, u x ≤ ‖U x‖ ∧ ‖U x‖ ≤ L*u x := by
  let T := coefficientMap (K:=K) f
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply hzero x
    have h1 := (h x).1
    have hsum : (∑ i, x i • f i) = 0 := hx
    rw [hsum,norm_zero] at h1
    exact nonpos_of_mul_nonpos_right h1 ha
  let S := Submodule.span K (Set.range f)
  have hTS : ∀ x, T x ∈ S := by
    intro x
    change coefficientMap (K:=K) f x ∈ Submodule.span K (Set.range f)
    rw [← coefficientMap_range (K:=K) f]
    exact LinearMap.mem_range.mpr ⟨x,rfl⟩
  let Q : (Fin n → K) →ₗ[K] S := T.codRestrict S hTS
  have hQ : Function.Bijective Q := by
    constructor
    · intro x y hxy
      apply hinj
      exact congrArg Subtype.val hxy
    · intro y
      have hy : (y : E) ∈ LinearMap.range T := by
        change (y:E) ∈ LinearMap.range (coefficientMap (K:=K) f)
        rw [coefficientMap_range]
        exact y.property
      obtain ⟨x,hx⟩ := LinearMap.mem_range.mp hy
      exact ⟨x,Subtype.ext hx⟩
  let V := LinearEquiv.ofBijective Q hQ
  have hnorm (x) : ‖V x‖ = ‖∑ i, x i • f i‖ := rfl
  have haK : (a : K) ≠ 0 := by
    intro he
    have he' : ‖(a:K)‖ = 0 := by rw [he,norm_zero]
    rw [RCLike.norm_ofReal,abs_of_pos ha] at he'
    exact ha.ne' he'
  let U := V.trans (LinearEquiv.smulOfNeZero K S (a:K)⁻¹ (inv_ne_zero haK))
  refine ⟨U,fun x => ?_⟩
  have hU : ‖U x‖ = ‖∑ i, x i • f i‖ / a := by
    change ‖(a:K)⁻¹ • V x‖ = _
    rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_pos ha,hnorm,div_eq_inv_mul]
  rw [hU]
  exact ⟨(le_div_iff₀ ha).2 (by simpa [mul_comm] using (h x).1),
    (div_le_iff₀ ha).2 (by simpa [mul_assoc,mul_left_comm,mul_comm] using (h x).2)⟩

#print axioms coefficientMap_range
#print axioms normalized_span_equivalence
end
end RosIndependentTransferCore
