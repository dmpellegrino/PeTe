import LPChunks.PartialColoringMoments
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open scoped BigOperators

namespace PTColoring

section FiniteWalk

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Constraints whose current evaluation is within delta of the
boundary. Zero thresholds are frozen from the initial state. -/
noncomputable def lmActive (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta : ℝ) (x : E) : Finset I := by
  classical
  exact S.filter (fun i => bound i-delta ≤ |@inner ℝ E _ x (v i)|)

noncomputable def lmFree (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta : ℝ) (x : E) : Submodule ℝ E := by
  classical
  exact (Submodule.span ℝ (↑((lmActive S v bound delta x).image v) : Set E))ᗮ

noncomputable def lmFreeBasis (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta : ℝ) (x : E) :
    Fin (Module.finrank ℝ (lmFree S v bound delta x)) → E :=
  fun i => (stdOrthonormalBasis ℝ (lmFree S v bound delta x) i : E)

theorem lm_free_basis_orthonormal (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta : ℝ) (x : E) :
    Orthonormal ℝ (lmFreeBasis S v bound delta x) := by
  exact (stdOrthonormalBasis ℝ (lmFree S v bound delta x)).orthonormal.comp_linearIsometry
    (lmFree S v bound delta x).subtypeₗᵢ

omit [FiniteDimensional ℝ E] in
theorem lm_active_membership (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta : ℝ) (x : E) (i : I) :
    i ∈ lmActive S v bound delta x ↔
      i ∈ S ∧ bound i-delta ≤ |@inner ℝ E _ x (v i)| := by
  classical
  simp [lmActive]

/-- The free-space dimension loses at most one for each active
constraint, even when the list contains repeated normal vectors. -/
theorem lm_free_rank_lower (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta : ℝ) (x : E) :
    Module.finrank ℝ E ≤ (lmActive S v bound delta x).card +
      Module.finrank ℝ (lmFree S v bound delta x) := by
  classical
  let A := lmActive S v bound delta x
  have h := lm_free_dimension (A.image v)
  exact h.trans (Nat.add_le_add_right Finset.card_image_le _)

noncomputable def lmIncrement (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta : ℝ) (x : E)
    (p : lmPath Bool (Module.finrank ℝ E)) : E :=
  lmSignedVector (lmPad (lmFreeBasis S v bound delta x)) (Module.finrank ℝ E) p

noncomputable def lmNext (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta gamma : ℝ) (x : E)
    (p : lmPath Bool (Module.finrank ℝ E)) : E :=
  x+gamma • lmIncrement S v bound delta x p

theorem lm_increment_energy (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta : ℝ) (x : E)
    (p : lmPath Bool (Module.finrank ℝ E)) :
    ‖lmIncrement S v bound delta x p‖^2 =
      (Module.finrank ℝ (lmFree S v bound delta x) : ℝ) := by
  exact lm_padded_basis_energy (lmFreeBasis S v bound delta x)
    (lm_free_basis_orthonormal S v bound delta x)
    (Submodule.finrank_le _) p

theorem lm_increment_norm (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta : ℝ) (x : E)
    (p : lmPath Bool (Module.finrank ℝ E)) :
    ‖lmIncrement S v bound delta x p‖ ≤ Real.sqrt (Module.finrank ℝ E : ℝ) :=
  lm_padded_basis_norm (lmFreeBasis S v bound delta x)
    (lm_free_basis_orthonormal S v bound delta x) (Submodule.finrank_le _) p

/-- Active constraints are orthogonal to every possible increment,
not merely to the mean increment. -/
theorem lm_increment_frozen (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta : ℝ) (x : E)
    (p : lmPath Bool (Module.finrank ℝ E)) (i : I)
    (hi : i ∈ lmActive S v bound delta x) :
    @inner ℝ E _ (lmIncrement S v bound delta x p) (v i) = 0 := by
  classical
  apply lm_signed_vector_orthogonal
  intro k _
  by_cases hk : k < Module.finrank ℝ (lmFree S v bound delta x)
  · rw [lmPad, dif_pos hk]
    let b := stdOrthonormalBasis ℝ (lmFree S v bound delta x) ⟨k,hk⟩
    have hb := b.property
    change (b : E) ∈ (Submodule.span ℝ
      (↑((lmActive S v bound delta x).image v) : Set E))ᗮ at hb
    exact (Submodule.mem_orthogonal' _ _).mp hb (v i)
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i,hi,rfl⟩)))
  · simp [lmPad, hk]

/-- Every transition is feasible and every active constraint has
exactly the same value at the next state. -/
theorem lm_next_feasible (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta gamma : ℝ) (x : E)
    (p : lmPath Bool (Module.finrank ℝ E))
    (hg : 0 ≤ gamma)
    (hsize : gamma*Real.sqrt (Module.finrank ℝ E : ℝ) ≤ delta)
    (hv : ∀ i ∈ S, ‖v i‖ ≤ 1)
    (hx : ∀ i ∈ S, |@inner ℝ E _ x (v i)| ≤ bound i) :
    (∀ i ∈ S, |@inner ℝ E _ (lmNext S v bound delta gamma x p) (v i)| ≤ bound i) ∧
    (∀ i ∈ lmActive S v bound delta x,
      @inner ℝ E _ (lmNext S v bound delta gamma x p) (v i) =
        @inner ℝ E _ x (v i)) := by
  have hstep : ∀ i ∈ S, |gamma*@inner ℝ E _ (lmIncrement S v bound delta x p) (v i)| ≤ delta := by
    intro i hi
    rw [abs_mul, abs_of_nonneg hg]
    apply (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hg).trans
    have hn := lm_increment_norm S v bound delta x p
    have hprod : ‖lmIncrement S v bound delta x p‖*‖v i‖ ≤
        Real.sqrt (Module.finrank ℝ E : ℝ) := by
      simpa only [mul_one] using mul_le_mul hn (hv i hi)
        (norm_nonneg _) (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left hprod hg).trans hsize
  constructor
  · intro i hi
    have hzero : bound i-delta ≤ |@inner ℝ E _ x (v i)| →
        gamma*@inner ℝ E _ (lmIncrement S v bound delta x p) (v i) = 0 := by
      intro ha
      rw [lm_increment_frozen S v bound delta x p i
        ((lm_active_membership S v bound delta x i).2 ⟨hi,ha⟩),mul_zero]
    have h := lm_scalar_feasible_step
      (@inner ℝ E _ x (v i))
      (gamma*@inner ℝ E _ (lmIncrement S v bound delta x p) (v i))
      (bound i) delta (hx i hi) (hstep i hi) hzero
    simpa only [lmNext,inner_add_left,real_inner_smul_left] using h.1
  · intro i hi
    simp only [lmNext,inner_add_left,real_inner_smul_left,
      lm_increment_frozen S v bound delta x p i hi,mul_zero,add_zero]

theorem lm_active_monotone (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta gamma : ℝ) (x : E)
    (p : lmPath Bool (Module.finrank ℝ E)) :
    lmActive S v bound delta x ⊆
      lmActive S v bound delta (lmNext S v bound delta gamma x p) := by
  intro i hi
  have h := (lm_active_membership S v bound delta x i).1 hi
  apply (lm_active_membership S v bound delta _ i).2
  refine ⟨h.1,?_⟩
  simpa only [lmNext,inner_add_left,real_inner_smul_left,
    lm_increment_frozen S v bound delta x p i hi,mul_zero,add_zero] using h.2

#print axioms lm_free_basis_orthonormal
#print axioms lm_active_membership
#print axioms lm_free_rank_lower
#print axioms lm_increment_energy
#print axioms lm_increment_norm
#print axioms lm_increment_frozen
#print axioms lm_next_feasible
#print axioms lm_active_monotone


/-- Exact conditional energy increase of the concrete walk.
The cross term vanishes by the centered fair-sign law. -/
theorem lm_next_energy (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta gamma : ℝ) (x : E) :
    (∑ p : lmPath Bool (Module.finrank ℝ E),
      lmFairWeight (Module.finrank ℝ E) p *
        ‖lmNext S v bound delta gamma x p‖^2) =
      ‖x‖^2+gamma^2*(Module.finrank ℝ (lmFree S v bound delta x) : ℝ) := by
  let N := Module.finrank ℝ E
  let d : ℝ := Module.finrank ℝ (lmFree S v bound delta x)
  let w := lmFairWeight N
  let U := lmIncrement S v bound delta x
  have hw : (∑ p : lmPath Bool N, w p) = 1 := lm_fair_weight_total N
  have hc : (∑ p : lmPath Bool N, w p*@inner ℝ E _ (U p) x) = 0 :=
    lm_signed_vector_centered (lmPad (lmFreeBasis S v bound delta x)) x N
  have hterm (p : lmPath Bool N) :
      ‖lmNext S v bound delta gamma x p‖^2 =
        ‖x‖^2+2*gamma*@inner ℝ E _ (U p) x+gamma^2*d := by
    change ‖x+gamma • U p‖^2 = _
    rw [norm_add_sq_real, real_inner_comm (gamma • U p) x,
      real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      show ‖U p‖^2 = d from lm_increment_energy S v bound delta x p]
    ring
  change (∑ p : lmPath Bool N, w p*‖lmNext S v bound delta gamma x p‖^2) = _
  calc
    _ = ∑ p : lmPath Bool N, (w p*(‖x‖^2+gamma^2*d)+
        (2*gamma)*(w p*@inner ℝ E _ (U p) x)) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [hterm]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw, hc,
        one_mul, mul_zero, add_zero]

/-- Conditional exponential moment for the concrete transition. -/
theorem lm_next_mgf (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta gamma : ℝ) (x u : E)
    (hu : ‖u‖ ≤ 1) (t : ℝ) :
    (∑ p : lmPath Bool (Module.finrank ℝ E),
      lmFairWeight (Module.finrank ℝ E) p *
        Real.exp (t*(@inner ℝ E _ (lmNext S v bound delta gamma x p) u-
          @inner ℝ E _ x u))) ≤ Real.exp (gamma^2*t^2/2) := by
  have h := lm_padded_basis_mgf (lmFreeBasis S v bound delta x)
    (lm_free_basis_orthonormal S v bound delta x) (Submodule.finrank_le _)
    u hu (t*gamma)
  have hterm (p : lmPath Bool (Module.finrank ℝ E)) :
      t*(@inner ℝ E _ (lmNext S v bound delta gamma x p) u-
        @inner ℝ E _ x u) =
      (t*gamma)*@inner ℝ E _ (lmIncrement S v bound delta x p) u := by
    simp only [lmNext, inner_add_left, real_inner_smul_left]
    ring
  calc
    _ = ∑ p : lmPath Bool (Module.finrank ℝ E),
      lmFairWeight (Module.finrank ℝ E) p *
      Real.exp ((t*gamma)*@inner ℝ E _ (lmIncrement S v bound delta x p) u) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [hterm p]
    _ ≤ Real.exp ((t*gamma)^2/2) := h
    _ = _ := by rw [show (t*gamma)^2/2 = gamma^2*t^2/2 by ring]

/-- The free dimension yields the local lower bound on energy. -/
theorem lm_next_energy_lower (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta gamma : ℝ) (x : E) :
    ‖x‖^2+gamma^2*((Module.finrank ℝ E : ℝ)-
      ((lmActive S v bound delta x).card : ℝ)) ≤
      ∑ p : lmPath Bool (Module.finrank ℝ E),
        lmFairWeight (Module.finrank ℝ E) p *
          ‖lmNext S v bound delta gamma x p‖^2 := by
  rw [lm_next_energy]
  have h := lm_free_rank_lower S v bound delta x
  have hc : (Module.finrank ℝ E : ℝ) ≤
      ((lmActive S v bound delta x).card : ℝ)+
      (Module.finrank ℝ (lmFree S v bound delta x) : ℝ) := by exact_mod_cast h
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add.mpr (by linarith only [hc])) (sq_nonneg gamma)) _

/-- Global energy versus the terminal count for the concrete walk. -/
theorem lm_concrete_energy_count (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta gamma : ℝ) (n : ℕ) (x : E) :
    ‖x‖^2+(n : ℝ)*gamma^2*(Module.finrank ℝ E : ℝ) ≤
      lmWalkAverage (lmFairWeight (Module.finrank ℝ E))
        (lmNext S v bound delta gamma) (fun y => ‖y‖^2) n x+
      (n : ℝ)*gamma^2*
        lmWalkAverage (lmFairWeight (Module.finrank ℝ E))
          (lmNext S v bound delta gamma)
          (fun y => ((lmActive S v bound delta y).card : ℝ)) n x := by
  refine lm_walk_energy_count (lmFairWeight (Module.finrank ℝ E))
    (lmNext S v bound delta gamma) (fun y : E => ‖y‖^2)
    (fun y : E => ((lmActive S v bound delta y).card : ℝ))
    (Module.finrank ℝ E : ℝ) (gamma^2) (sq_nonneg gamma)
    (lm_fair_weight_nonneg _) (lm_fair_weight_total _) ?_ ?_ n x
  · intro y p
    change ((lmActive S v bound delta y).card : ℝ) ≤
      ((lmActive S v bound delta (lmNext S v bound delta gamma y p)).card : ℝ)
    exact Nat.cast_le.mpr (Finset.card_le_card (lm_active_monotone S v bound delta gamma y p))
  · exact lm_next_energy_lower S v bound delta gamma

#print axioms lm_next_energy
#print axioms lm_next_mgf
#print axioms lm_next_energy_lower
#print axioms lm_concrete_energy_count


/-- The explicit final law of the concrete walk has the required
exponential moments for every normal of norm at most one. -/
theorem lm_terminal_mgf (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta gamma : ℝ) (n : ℕ) (u : E)
    (hu : ‖u‖ ≤ 1) (t : ℝ) :
    (∑ p : lmPath (lmPath Bool (Module.finrank ℝ E)) n,
      lmPathWeight (lmFairWeight (Module.finrank ℝ E)) n p *
        Real.exp (t*@inner ℝ E _
          (lmPathEnd (lmNext S v bound delta gamma) n 0 p) u)) ≤
    Real.exp ((n : ℝ)*gamma^2*t^2/2) := by
  rw [← lm_path_average_eq (lmFairWeight (Module.finrank ℝ E))
    (lmNext S v bound delta gamma) (fun x : E => Real.exp (t*@inner ℝ E _ x u)) n (0:E)]
  exact lm_walk_mgf (lmFairWeight (Module.finrank ℝ E))
    (lmNext S v bound delta gamma) (fun x => @inner ℝ E _ x u)
    gamma t (lm_fair_weight_nonneg _) (fun x => lm_next_mgf S v bound delta gamma x u hu t)
    n 0 (by simp)

/-- Every terminal point of the concrete walk remains feasible. -/
theorem lm_terminal_feasible (S : Finset I) (v : I → E)
    (bound : I → ℝ) (delta gamma : ℝ) (n : ℕ)
    (hg : 0 ≤ gamma)
    (hsize : gamma*Real.sqrt (Module.finrank ℝ E : ℝ) ≤ delta)
    (hv : ∀ i ∈ S, ‖v i‖ ≤ 1)
    (hb : ∀ i ∈ S, 0 ≤ bound i)
    (p : lmPath (lmPath Bool (Module.finrank ℝ E)) n) :
    ∀ i ∈ S, |@inner ℝ E _
      (lmPathEnd (lmNext S v bound delta gamma) n 0 p) (v i)| ≤ bound i := by
  apply lm_path_invariant (lmNext S v bound delta gamma)
    (fun x => ∀ i ∈ S, |@inner ℝ E _ x (v i)| ≤ bound i)
    (fun x q hx => (lm_next_feasible S v bound delta gamma x q hg hsize hv hx).1)
    n 0 p
  intro i hi
  simpa using hb i hi

/-- The expected number of active constraints is the sum of the
individual probabilities of being active. -/
theorem lm_expected_active_card {Ω : Type*} [Fintype Ω] [DecidableEq I]
    (w : Ω → ℝ) (S : Finset I) (A : Ω → Finset I)
    (hA : ∀ p, A p ⊆ S) :
    (∑ p, w p*((A p).card : ℝ)) =
      ∑ i ∈ S, ∑ p, if i ∈ A p then w p else 0 := by
  classical
  calc
    _ = ∑ p, ∑ i ∈ S, if i ∈ A p then w p else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      have hfilter : S.filter (fun i => i ∈ A p) = A p := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hi => ⟨hA p hi,hi⟩⟩
      rw [hfilter]
      simp [mul_comm]
    _ = _ := Finset.sum_comm

/-- The finite-walk argument for two disjoint groups of constraints.
The first group is the coordinate box; the second has the Lovett–
Meka exponential budget. The sole geometric premise about the
first group is the elementary energy bound for feasible points. -/
theorem lm_finite_group_coloring [DecidableEq I] (C D : Finset I) (v : I → E)
    (bound : I → ℝ) (delta gamma : ℝ) (n : ℕ)
    (hdis : Disjoint C D) (hN : 0 < Module.finrank ℝ E)
    (hd : 0 ≤ delta ∧ delta ≤ 1/16) (hg : 0 ≤ gamma)
    (hsize : gamma*Real.sqrt (Module.finrank ℝ E : ℝ) ≤ delta)
    (htime : 6 ≤ (n : ℝ)*gamma^2 ∧ (n : ℝ)*gamma^2 ≤ 7)
    (hv : ∀ i ∈ C ∪ D, ‖v i‖ ≤ 1)
    (hb : ∀ i ∈ C ∪ D, 0 ≤ bound i)
    (henergy : ∀ x : E, (∀ i ∈ C, |@inner ℝ E _ x (v i)| ≤ bound i) →
      ‖x‖^2 ≤ (Module.finrank ℝ E : ℝ))
    (hbudget : (∑ i ∈ D, Real.exp (-(bound i)^2/16)) ≤
      (Module.finrank ℝ E : ℝ)/16) :
    ∃ x : E, (∀ i ∈ C ∪ D, |@inner ℝ E _ x (v i)| ≤ bound i) ∧
      Module.finrank ℝ E ≤ 2*(lmActive C v bound delta x).card := by
  classical
  let M := Module.finrank ℝ E
  let S := C ∪ D
  let B : Type := lmPath Bool M
  let Ω : Type := lmPath B n
  let w : Ω → ℝ := lmPathWeight (lmFairWeight M) n
  let X : Ω → E := lmPathEnd (lmNext S v bound delta gamma) n 0
  let F : Ω → Finset I := fun p => lmActive C v bound delta (X p)
  let G : Ω → Finset I := fun p => lmActive D v bound delta (X p)
  have hw : ∀ p : Ω, 0 ≤ w p :=
    lm_path_weight_nonneg (lmFairWeight M) (lm_fair_weight_nonneg M) n
  have hw1 : (∑ p : Ω, w p) = 1 :=
    lm_path_weight_total (lmFairWeight M) (lm_fair_weight_total M) n
  have hfeas : ∀ p : Ω, ∀ i ∈ S, |@inner ℝ E _ (X p) (v i)| ≤ bound i :=
    lm_terminal_feasible S v bound delta gamma n hg hsize hv hb
  have hFsub : ∀ p : Ω, F p ⊆ C := by
    intro p i hi
    exact ((lm_active_membership C v bound delta (X p) i).1 hi).1
  have hGsub : ∀ p : Ω, G p ⊆ D := by
    intro p i hi
    exact ((lm_active_membership D v bound delta (X p) i).1 hi).1
  have hsplit : ∀ p : Ω, (lmActive S v bound delta (X p)).card =
      (F p).card+(G p).card := by
    intro p
    have heq : lmActive S v bound delta (X p) = F p ∪ G p := by
      ext i
      simp only [lm_active_membership, Finset.mem_union, F, G, S]
      tauto
    rw [heq, Finset.card_union_of_disjoint
      (hdis.mono (hFsub p) (hGsub p))]
  have hV : 0 < (n : ℝ)*gamma^2 := by linarith only [htime.1]
  have hprob : ∀ i ∈ D, (∑ p : Ω, if i ∈ G p then w p else 0) ≤
      2*Real.exp (-(bound i)^2/16) := by
    intro i hi
    apply lm_frozen_probability w (fun p => @inner ℝ E _ (X p) (v i))
      (fun p => i ∈ G p) (bound i) delta ((n : ℝ)*gamma^2)
      (hb i (Finset.mem_union_right _ hi)) hd hV htime.2 hw hw1
    · intro p hp
      exact ((lm_active_membership D v bound delta (X p) i).1 hp).2
    · intro t
      exact lm_terminal_mgf S v bound delta gamma n (v i)
        (hv i (Finset.mem_union_right _ hi)) t
  have hG : (∑ p : Ω, w p*((G p).card : ℝ)) ≤ (M : ℝ)/8 := by
    rw [lm_expected_active_card w D G hGsub]
    exact lm_tight_constraint_budget D bound
      (fun i => ∑ p : Ω, if i ∈ G p then w p else 0) (M : ℝ) hprob hbudget
  have hE : (∑ p : Ω, w p*‖X p‖^2) ≤ (M : ℝ) := by
    calc
      _ ≤ ∑ p : Ω, w p*(M : ℝ) :=
        Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left
          (henergy (X p) (fun i hi => hfeas p i (Finset.mem_union_left _ hi))) (hw p))
      _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]
  have hglobal := lm_concrete_energy_count S v bound delta gamma n (0 : E)
  rw [lm_path_average_eq, lm_path_average_eq] at hglobal
  have hsplitAvg : (∑ p : Ω, w p*((lmActive S v bound delta (X p)).card : ℝ)) =
      (∑ p : Ω, w p*((F p).card : ℝ))+(∑ p : Ω, w p*((G p).card : ℝ)) := by
    simp_rw [hsplit, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  change ‖(0:E)‖^2+(n : ℝ)*gamma^2*(M : ℝ) ≤
    (∑ p : Ω, w p*‖X p‖^2)+(n : ℝ)*gamma^2*
      (∑ p : Ω, w p*((lmActive S v bound delta (X p)).card : ℝ)) at hglobal
  rw [hsplitAvg] at hglobal
  simp only [norm_zero, zero_pow, Nat.succ_ne_zero, zero_add] at hglobal
  by_contra hn
  have hn' : ∀ x : E, (∀ i ∈ S, |@inner ℝ E _ x (v i)| ≤ bound i) →
      2*(lmActive C v bound delta x).card < M := by
    intro x hx
    exact Nat.lt_of_not_ge (fun h => hn ⟨x,hx,h⟩)
  have hF : (∑ p : Ω, w p*((F p).card : ℝ)) ≤ (M : ℝ)/2 := by
    have hpoint : ∀ p : Ω, ((F p).card : ℝ) ≤ (M : ℝ)/2 := by
      intro p
      have h := hn' (X p) (hfeas p)
      have hc : (2:ℝ)*((F p).card : ℝ) < (M : ℝ) := by exact_mod_cast h
      linarith only [hc]
    calc
      _ ≤ ∑ p : Ω, w p*((M : ℝ)/2) :=
        Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hpoint p) (hw p))
      _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]
  have hsum : (∑ p : Ω, w p*((F p).card : ℝ))+
      (∑ p : Ω, w p*((G p).card : ℝ)) ≤ 5*(M : ℝ)/8 := by
    linarith only [hF,hG]
  have hmul := mul_le_mul_of_nonneg_left hsum hV.le
  have hM : 0 < (M : ℝ) := by exact_mod_cast hN
  have htimeM := mul_le_mul_of_nonneg_right htime.1 hM.le
  nlinarith only [hglobal,hE,hmul,htimeM,hM]

#print axioms lm_terminal_mgf
#print axioms lm_terminal_feasible
#print axioms lm_expected_active_card
#print axioms lm_finite_group_coloring

end FiniteWalk

end PTColoring

