import RosWeightedRank
import RosWeightedAssembly
open Finset
namespace RosWeighted
noncomputable section

/-- Lists of different sizes with balanced sampling in each list. -/
structure SamplingArray {J M : ℕ} (l : Fin J → ℕ) (K : Type) where
  pick : (j : Fin J) → Fin M → Fin (l j)
  phase : Fin M → Fin J → K
  balanced : ∀ (j : Fin J) (a : Fin (l j)),
    (univ.filter fun s : Fin M => pick j s = a).card = M/l j

def listMoment {J : ℕ} {l : Fin J → ℕ} {K : Type} [NormedField K]
    (r : ℝ) (g : (j : Fin J) → Fin (l j) → K) : ℝ :=
  ∑ j, ((∑ a, ‖g j a‖^r)/(l j:ℝ))

def sampleValue {J M : ℕ} {l : Fin J → ℕ} {K : Type} [NormedField K]
    (A : SamplingArray (M:=M) l K) (g : (j : Fin J) → Fin (l j) → K) (s : Fin M) : K :=
  ∑ j, A.phase s j*g j (A.pick j s)

def sampleMoment {J M : ℕ} {l : Fin J → ℕ} {K : Type} [NormedField K]
    (r : ℝ) (A : SamplingArray (M:=M) l K) (g : (j : Fin J) → Fin (l j) → K) : ℝ :=
  (∑ s, ‖sampleValue A g s‖^r)/(M:ℝ)

/-- Exact finite combinatorial formulation of the sampling lemma.
This is a specification, not an axiom and not yet a proved theorem.
The Gaussian moment beta and phase alphabet are explicit parameters. -/
def SamplingApproximation {K : Type} [NormedField K] (p beta : ℝ) (phaseOK : K → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (J M : ℕ) (l : Fin J → ℕ),
      0 < M → (∀ j, 0 < l j) → (∀ j, l j ∣ M) →
      Antitone l → (∑ j, ((l j:ℝ)/M)^(1/(p-1))) ≤ c →
      ∃ A : SamplingArray (M:=M) l K, (∀ s j, phaseOK (A.phase s j)) ∧
        ∀ g : (j : Fin J) → Fin (l j) → K,
          listMoment 2 g ≤ 1 → listMoment p g ≤ c →
          |sampleMoment p A g-beta*(listMoment 2 g)^(p/2)| ≤ δ

def realPhase (x : ℝ) : Prop := x=1 ∨ x= -1
def complexPhase (x : ℂ) : Prop := x=1 ∨ x= -1 ∨ x=Complex.I ∨ x= -Complex.I

/-- An exact consequence of the equal-fiber requirement: each list's
empirical moment is unchanged by balanced sampling (before adding lists). -/
theorem balanced_moment {J M : ℕ} {l : Fin J → ℕ} {K : Type} [NormedField K]
    (A : SamplingArray (M:=M) l K) (hM : 0 < M) (hl : ∀ j, 0 < l j)
    (hd : ∀ j, l j ∣ M) (j : Fin J) (g : Fin (l j) → K) (r : ℝ) :
    (∑ s : Fin M, ‖g (A.pick j s)‖^r)/(M:ℝ) = (∑ a, ‖g a‖^r)/(l j:ℝ) := by
  have hf : (∑ s : Fin M, ‖g (A.pick j s)‖^r) =
      ∑ a : Fin (l j), ∑ s ∈ univ.filter (fun s : Fin M => A.pick j s=a), ‖g a‖^r := by
    symm
    exact sum_fiberwise_of_maps_to' (fun _ _ => mem_univ _) _
  simp_rw [sum_const, A.balanced, nsmul_eq_mul, ← mul_sum] at hf
  rw [hf]
  have hcast : ((M/l j:ℕ):ℝ) = (M:ℝ)/(l j:ℝ) := by
    exact Nat.cast_div (hd j) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hl j)))
  rw [hcast]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM), Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hl j))]
  <;> ring

#print axioms balanced_moment
end
end RosWeighted
