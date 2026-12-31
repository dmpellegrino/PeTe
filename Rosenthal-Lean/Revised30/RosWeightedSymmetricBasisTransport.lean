import RosWeightedLargeDistTerminal
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n N k : ℕ}

def SpaceFits (p : ℝ≥0∞) [Fact (1 ≤ p)] (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ℝ) (N : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ T : E →ₗ[ℝ] (Fin N → ℝ), ∀ x,
    a*‖x‖ ≤ RosComplex.lp p (T x) ∧ RosComplex.lp p (T x) ≤ a*D*‖x‖

def SymmetricXModel (p : ℝ≥0∞) [Fact (1 ≤ p)] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (w L : ℝ) : Prop :=
  ∃ U : (Fin n → ℝ) ≃ₗ[ℝ] E, ∀ x, X p (fun _ => w) x ≤ ‖U x‖ ∧
    ‖U x‖ ≤ L*X p (fun _ => w) x

/-- A normalized K-symmetric basis: signed permutations are bounded by K. -/
def IsNormalizedKSymmetric (b : Basis (Fin n) ℝ E) (K : ℝ) : Prop :=
    (∀ i, ‖b i‖ = 1) ∧ ∀ (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ),
      (∀ i, |s i| = 1) → ∀ x : E,
        ‖b.equivFun.symm (fun i => s i*b.equivFun x (σ i))‖ ≤ K*‖x‖

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem symmetricBasis_transport_to_model (w L D : ℝ) (hL : 1 ≤ L) (hD : 1 ≤ D)
    (hm : SymmetricXModel p E n w L) (hf : SpaceFits p E D N) :
    Fits p (K:=ℝ) (fun _ : Fin n => w) (L*D) N := by
  obtain ⟨U,hU⟩ := hm
  obtain ⟨a,ha,T,hT⟩ := hf
  refine ⟨a,ha,T.comp U.toLinearMap,?_⟩
  intro x
  change a*X p (fun _ => w) x ≤ RosComplex.lp p (T (U x)) ∧
    RosComplex.lp p (T (U x)) ≤ a*(L*D)*X p (fun _ => w) x
  exact ⟨(mul_le_mul_of_nonneg_left (hU x).1 ha.le).trans (hT (U x)).1,
    ((hT (U x)).2.trans (mul_le_mul_of_nonneg_left (hU x).2
      (mul_nonneg ha.le (by linarith : 0 ≤ D)))).trans_eq (by ring)⟩

theorem symmetricBasis_transport_from_model (w L D : ℝ) (hL : 1 ≤ L) (hD : 1 ≤ D)
    (hm : SymmetricXModel p E n w L)
    (hf : Fits p (K:=ℝ) (fun _ : Fin n => w) D N) :
    SpaceFits p E (L*D) N := by
  obtain ⟨U,hU⟩ := hm
  obtain ⟨a,ha,T,hT⟩ := hf
  have hL0 : 0 < L := by linarith
  refine ⟨a/L,div_pos ha hL0,T.comp U.symm.toLinearMap,?_⟩
  intro x
  have hUx := hU (U.symm x)
  rw [U.apply_symm_apply] at hUx
  have hlow : ‖x‖/L ≤ X p (fun _ : Fin n => w) (U.symm x) := by
    exact (div_le_iff₀ hL0).2 (by simpa [mul_comm] using hUx.2)
  change a/L*‖x‖ ≤ RosComplex.lp p (T (U.symm x)) ∧
    RosComplex.lp p (T (U.symm x)) ≤ a/L*(L*D)*‖x‖
  constructor
  · exact (show a/L*‖x‖ ≤ a*X p (fun _ : Fin n => w) (U.symm x) by
      rw [show a/L*‖x‖=a*(‖x‖/L) by ring]
      exact mul_le_mul_of_nonneg_left hlow ha.le).trans (hT (U.symm x)).1
  · refine ((hT (U.symm x)).2.trans (mul_le_mul_of_nonneg_left hUx.1
      (mul_nonneg ha.le (by linarith : 0 ≤ D)))).trans_eq ?_
    field_simp [hL0.ne'] <;> ring

def EuclideanFitsSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (D : ℝ) (k : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ V : (Fin k → ℝ) →ₗ[ℝ] E, ∀ u,
    a*Real.sqrt (∑ i, (u i)^2) ≤ ‖V u‖ ∧ ‖V u‖ ≤ a*D*Real.sqrt (∑ i, (u i)^2)

def EuclideanFitsX (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (w : Fin n → ℝ) (D : ℝ) (k : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ V : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ), ∀ u,
    a*Real.sqrt (∑ i, (u i)^2) ≤ X p w (V u) ∧
    X p w (V u) ≤ a*D*Real.sqrt (∑ i, (u i)^2)

theorem symmetricBasis_section_to_model (w L D : ℝ) (hL : 1 ≤ L) (hD : 1 ≤ D)
    (hm : SymmetricXModel p E n w L) (hs : EuclideanFitsSpace E D k) :
    EuclideanFitsX p (fun _ : Fin n => w) (L*D) k := by
  obtain ⟨U,hU⟩ := hm
  obtain ⟨a,ha,V,hV⟩ := hs
  have hL0 : 0 < L := by linarith
  refine ⟨a/L,div_pos ha hL0,U.symm.toLinearMap.comp V,?_⟩
  intro u
  have h := hU (U.symm (V u))
  rw [U.apply_symm_apply] at h
  change a/L*Real.sqrt (∑ i, (u i)^2) ≤ X p (fun _ => w) (U.symm (V u)) ∧
    X p (fun _ => w) (U.symm (V u)) ≤ a/L*(L*D)*Real.sqrt (∑ i, (u i)^2)
  constructor
  · rw [show a/L*Real.sqrt (∑ i, (u i)^2) = (a*Real.sqrt (∑ i, (u i)^2))/L by ring]
    exact (div_le_iff₀ hL0).2 (by simpa [mul_comm] using ((hV u).1.trans h.2))
  · exact (h.1.trans (hV u).2).trans_eq (by field_simp [hL0.ne'] <;> ring)

theorem symmetricBasis_section_from_model (w L D : ℝ) (hL : 1 ≤ L) (hD : 1 ≤ D)
    (hm : SymmetricXModel p E n w L)
    (hs : EuclideanFitsX p (fun _ : Fin n => w) D k) :
    EuclideanFitsSpace E (L*D) k := by
  obtain ⟨U,hU⟩ := hm
  obtain ⟨a,ha,V,hV⟩ := hs
  refine ⟨a,ha,U.toLinearMap.comp V,?_⟩
  intro u
  change a*Real.sqrt (∑ i, (u i)^2) ≤ ‖U (V u)‖ ∧
    ‖U (V u)‖ ≤ a*(L*D)*Real.sqrt (∑ i, (u i)^2)
  exact ⟨(hV u).1.trans (hU (V u)).1,
    ((hU (V u)).2.trans (mul_le_mul_of_nonneg_left (hV u).2
      (by linarith : 0 ≤ L))).trans_eq (by ring)⟩

#print axioms symmetricBasis_transport_to_model
#print axioms symmetricBasis_transport_from_model
#print axioms symmetricBasis_section_to_model
#print axioms symmetricBasis_section_from_model
end
end RosWeighted
