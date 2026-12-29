/- Polynomial lifts into the closed C*-algebra, independent of its trace
   and parity star automorphisms. -/
import Qudit_V10_WordCStarSpan
import Qudit_V10_WeightedConcrete
open scoped BigOperators InnerProductSpace
namespace QuditWordCStar
open Classical QuditLemma61 QuditLemma61.Stage2
open QuditBlockTrace QuditVacuum62 QuditWeightedConcrete QuditTraceBridge
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 50000
variable {ν : Type*} [Fintype ν] {m r : ℕ}
local notation "W" => BW ν m r
local notation "A'" => algebra ν (Fin m)

theorem F_mem_span (b : ν → Fin r) (f : W → ℝ) :
    F b f ∈ wordSpan ν (Fin m) := by
  unfold F series
  apply Submodule.sum_mem
  intro w _
  by_cases h : Valid b w
  · simp only [pad_valid _ _ _ h,S]
    exact Submodule.smul_mem (wordSpan ν (Fin m)) (f w : ℂ) (tensor_mem _)
  · simp [pad,h]

def liftF (b : ν → Fin r) (f : W → ℝ) : A' :=
  ⟨F b f, (wordAlg ν (Fin m)).le_topologicalClosure (F_mem_span b f)⟩

@[simp] theorem liftF_coe (b : ν → Fin r) (f : W → ℝ) :
    (liftF b f : Op ν m) = F b f := rfl

def liftP (b : ν → Fin r) (i : ν) (f : W → ℝ) : A' :=
  liftF b (coeffProj b f i)

@[simp] theorem liftP_coe (b : ν → Fin r) (i : ν) (f : W → ℝ) :
    (liftP b i f : Op ν m) = P b i f := F_coeffProj b f i

theorem liftF_selfAdjoint (b : ν → Fin r) (f : W → ℝ) : IsSelfAdjoint (liftF b f) := by
  apply Subtype.ext
  exact F_selfadjoint b f

theorem liftP_selfAdjoint (b : ν → Fin r) (i : ν) (f : W → ℝ) : IsSelfAdjoint (liftP b i f) :=
  liftF_selfAdjoint b _

/-- Inclusion of the word C*-algebra in ambient bounded operators. -/
def wordInclusion : A' →⋆ₐ[ℝ] Op ν m where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem wordInclusion_injective : Function.Injective (wordInclusion : A' →⋆ₐ[ℝ] Op ν m) :=
  Subtype.val_injective

theorem wordInclusion_norm (X : A') : ‖X‖ = ‖wordInclusion (ν:=ν) (m:=m) X‖ := rfl

@[simp] theorem wordInclusion_liftF (b : ν → Fin r) (f : W → ℝ) :
    wordInclusion (ν:=ν) (m:=m) (liftF b f) = F b f := rfl

#print axioms F_mem_span
#print axioms liftF
#print axioms wordInclusion
#print axioms wordInclusion_norm
end
end QuditWordCStar
