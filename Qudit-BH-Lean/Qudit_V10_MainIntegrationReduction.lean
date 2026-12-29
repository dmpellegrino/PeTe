/- Final aggregation from local transversal residual estimates. -/
import Qudit_V10_MainIntegrationAbsorb
import Qudit_V10_ResidualIntegrationSeminorm
import Qudit_V10_ResidualIntegrationPartition
open scoped BigOperators
open Classical QuditExponentSelection QuditExponentDeduction QuditMatrixLeft
open QuditResidualIntegration QuditBlockReduction
namespace QuditMainIntegration
noncomputable section
attribute [local instance 10000] QuditMainIntegration.decEqUniform
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

def Transversal {ν A : Type*} [Fintype ν] {d : ℕ}
    (blk : ν → Fin d) (b : Supports ν d → (Fin d → A) → ℂ) : Prop :=
  ∀ S, ¬ retained S.val blk → ∀ t, b S t = 0

def TransversalEstimate (K : ℕ) (D : ℝ) : Prop :=
  ∀ (n d : ℕ), 0 < d → d ≤ n →
    ∀ (X : LocalBasis K n), BasisValid X →
    ∀ (b : Supports (Fin n) d → (Fin d → Alphabet K) → ℂ)
      (j : Fin d) (w : Supports (Fin n) (d-j) → ℝ) (blk : Fin n → Fin d),
      Transversal blk b →
      QuditWeights.Admissible (fun R : Supports (Fin n) (d-j) => R.val) w →
      (∑ R, w R * residual (fun S => ‖matrixHS (groupPart X b S)‖) j R) ≤
        D^d * ‖groupOperator X b‖ * (K:ℝ)^((j.val:ℝ)/2)

def MissingClassEstimate (K : ℕ) (D : ℝ) : Prop :=
  ∀ (n d : ℕ), 0 < d → d ≤ n →
    ∀ (X : LocalBasis K n), BasisValid X →
    ∀ (b : Supports (Fin n) d → (Fin d → Alphabet K) → ℂ)
      (j : Fin d) (w : Supports (Fin n) (d-j) → ℝ) (blk : Fin n → Fin d),
      Transversal blk b →
      QuditWeights.Admissible (fun R : Supports (Fin n) (d-j) => R.val) w →
      ∀ B : Finset (Fin d),
      (∑ R, if missingBlocks blk R.val = B then
        w R * residual (fun S => ‖matrixHS (groupPart X b S)‖) j R else 0) ≤
        D^d * ‖groupOperator X b‖ * (K:ℝ)^((j.val:ℝ)/2)

theorem transversal_of_missingClass (K : ℕ) (D : ℝ)
    (h : MissingClassEstimate K D) : TransversalEstimate K (2*D) := by
  intro n d hd hn X hX b j w blk hb hw
  have hh := sum_missing_bound blk (fun R : Supports (Fin n) (d-j) => R.val)
    (fun R => w R * residual (fun S => ‖matrixHS (groupPart X b S)‖) j R)
    (D^d * ‖groupOperator X b‖ * (K:ℝ)^((j.val:ℝ)/2))
    (h n d hd hn X hX b j w blk hb hw)
  calc
    _ ≤ (2:ℝ)^d * (D^d * ‖groupOperator X b‖ * (K:ℝ)^((j.val:ℝ)/2)) := hh
    _ = _ := by rw [mul_pow]; ring

section Group
variable {ν κ A : Type*} [Fintype ν] [Fintype κ] [Fintype A] {d : ℕ}

abbrev GroupIndex (ν A : Type*) [Fintype ν] (d : ℕ) :=
  Supports ν d × (Fin d → A)

def selectCoeff (b : Supports ν d → (Fin d → A) → ℂ) (blk : ν → Fin d) :
    Supports ν d → (Fin d → A) → ℂ :=
  fun S t => if retained S.val blk then b S t else 0

theorem selectCoeff_transversal (b : Supports ν d → (Fin d → A) → ℂ)
    (blk : ν→Fin d) : Transversal blk (selectCoeff b blk) := by
  intro S hS t
  simp [selectCoeff,hS]

theorem groupOperator_pair_sum (X : ν→Option A→Op κ)
    (b : Supports ν d→(Fin d→A)→ℂ) :
    (∑ p : GroupIndex ν A d, b p.1 p.2 • tensorWord X (groupWord p.1 p.2)) =
      groupOperator X b := by
  rw [Fintype.sum_prod_type]
  rfl

theorem select_eq_groupOperator (X : ν→Option A→Op κ)
    (b : Supports ν d→(Fin d→A)→ℂ) (blk : ν→Fin d) :
    select (fun p : GroupIndex ν A d => p.1.val)
      (fun p => b p.1 p.2 • tensorWord X (groupWord p.1 p.2)) blk =
        groupOperator X (selectCoeff b blk) := by
  rw [← groupOperator_pair_sum,select]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : retained p.1.val blk <;> simp [selectCoeff,h]

theorem groupWord_off (X : ν→Option A→Op κ) (hX : BasisValid X)
    (p : GroupIndex ν A d) (v : ν) (h : v ∉ p.1.val) :
    X v (groupWord p.1 p.2 v) = 1 := by
  rw [groupWord,dif_neg h,hX.1]

theorem groupWord_trace_zero [Nonempty κ] (X : ν→Option A→Op κ) (hX : BasisValid X)
    (p : GroupIndex ν A d) (v : ν) (h : v ∈ p.1.val) :
    QuditPartialTrace.normalizedTrace (X v (groupWord p.1 p.2 v)) = 0 := by
  rw [groupWord,dif_pos h]
  exact local_traceless' X hX v _
end Group

theorem rawResidual_of_transversal (K : ℕ) (hK : 2≤K) (D : ℝ) (hD : 0≤D)
    (h : TransversalEstimate K D) :
    RawResidualEstimate K ((2*Real.exp 1)*D) := by
  apply rawResidual_of_weights
  intro n d hd hn X hX b j w hw
  letI : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp
    (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hK)
  let N := fixedWeightSeminorm X d j w hw.1
  let S : GroupIndex (Fin n) (Alphabet K) d→Finset (Fin n) := fun p => p.1.val
  let Ts : GroupIndex (Fin n) (Alphabet K) d→Fin n→Op (Fin K) :=
    fun p v => X v (groupWord p.1 p.2 v)
  let A : GroupIndex (Fin n) (Alphabet K) d→Op (Fin n→Fin K) :=
    fun p => tensorWord X (groupWord p.1 p.2)
  let a : GroupIndex (Fin n) (Alphabet K) d→ℂ := fun p => b p.1 p.2
  let M : ℝ := D^d * (K:ℝ)^((j.val:ℝ)/2)
  have hloc (blk : Fin n→Fin d) :
      N (select S (fun p => a p • A p) blk) ≤ M * ‖select S (fun p => a p • A p) blk‖ := by
    change N (select (fun p : GroupIndex (Fin n) (Alphabet K) d => p.1.val)
      (fun p => b p.1 p.2 • tensorWord X (groupWord p.1 p.2)) blk) ≤
        M * ‖select (fun p : GroupIndex (Fin n) (Alphabet K) d => p.1.val)
          (fun p => b p.1 p.2 • tensorWord X (groupWord p.1 p.2)) blk‖
    rw [select_eq_groupOperator]
    unfold N
    rw [fixedWeightSeminorm_group X hX]
    calc
      _ ≤ D^d * ‖groupOperator X (selectCoeff b blk)‖ * (K:ℝ)^((j.val:ℝ)/2) :=
        h n d hd hn X hX (selectCoeff b blk) j w blk (selectCoeff_transversal b blk) hw
      _ = _ := by unfold M; ring
  have hb := QuditBlockConcrete.block_reduction_full hd S (fun p => p.1.property)
    Ts A a (fun p x y => tensorWord_coord X (groupWord p.1 p.2) x y)
    (fun p v hv => groupWord_trace_zero X hX p v hv)
    (fun p v hv => groupWord_off X hX p v hv) N M (by unfold M; positivity) hloc
  change N (∑ p : GroupIndex (Fin n) (Alphabet K) d,
    b p.1 p.2 • tensorWord X (groupWord p.1 p.2)) ≤
      (2 * Real.exp 1)^d * M * ‖∑ p : GroupIndex (Fin n) (Alphabet K) d,
        b p.1 p.2 • tensorWord X (groupWord p.1 p.2)‖ at hb
  rw [groupOperator_pair_sum] at hb
  unfold N at hb
  rw [fixedWeightSeminorm_group X hX] at hb
  calc
    _ ≤ (2 * Real.exp 1)^d * M * ‖groupOperator X b‖ := hb
    _ = _ := by unfold M; rw [mul_pow]; ring

theorem conjecture_upper_of_missingClass (D : ℝ) (hD : 0<D)
    (h : ∀ K : ℕ, 2≤K → MissingClassEstimate K D) :
    ∃ C : ℝ, 0<C ∧ ∀ K : ℕ, 2≤K → beta K ≤ C * (K:ℝ)^(1/4:ℝ) := by
  apply conjecture_upper_of_rawResidual ((2*Real.exp 1)*(2*D)) (by positivity)
  intro K hK
  exact rawResidual_of_transversal K hK (2*D) (by positivity)
    (transversal_of_missingClass K D (h K hK))

end
end QuditMainIntegration
#print axioms QuditMainIntegration.transversal_of_missingClass
#print axioms QuditMainIntegration.select_eq_groupOperator
#print axioms QuditMainIntegration.rawResidual_of_transversal
#print axioms QuditMainIntegration.conjecture_upper_of_missingClass
