import FarmerJohnson.IntegralCZeroBlocks
import Mathlib.Logic.Encodable.Basic

/-! Isometric flattening of countably many finite sup-norm blocks
into the actual scalar c₀ space. Empty and unused coordinates are zero. -/
open scoped ENNReal Topology BigOperators
open Filter
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable (ι : ℕ → Type*) [∀ j, Fintype (ι j)] [∀ j, Encodable (ι j)]

abbrev ScalarCZero := cZeroBlocks (E:=fun _ : ℕ => ℝ)

def flatCoord (x : cZeroBlocks (E:=fun j => ι j → ℝ)) (k : ℕ) : ℝ :=
  match Encodable.decode₂ (Sigma ι) k with
  | some ji => x.val ji.1 ji.2
  | none => 0

theorem flatCoord_encoded (x : cZeroBlocks (E:=fun j => ι j → ℝ)) (j : ℕ) (i : ι j) :
    flatCoord ι x (Encodable.encode (⟨j,i⟩ : Sigma ι)) = x.val j i := by
  unfold flatCoord
  rw [Encodable.decode₂_encode]

theorem flatCoord_bound (x : cZeroBlocks (E:=fun j => ι j → ℝ)) (k : ℕ) :
    ‖flatCoord ι x k‖ ≤ ‖x.val‖ := by
  unfold flatCoord
  split
  · rename_i a h
    exact (norm_le_pi_norm (x.val a.1) a.2).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero x.val a.1)
  · simp

def flattenLp (x : cZeroBlocks (E:=fun j => ι j → ℝ)) : lp (fun _ : ℕ => ℝ) ∞ :=
  ⟨flatCoord ι x,memℓp_infty ⟨‖x.val‖,by rintro _ ⟨k,rfl⟩; exact flatCoord_bound ι x k⟩⟩

theorem flatten_vanishes (x : cZeroBlocks (E:=fun j => ι j → ℝ)) :
    flattenLp ι x ∈ cZeroBlocks := by
  change Tendsto (fun k => ‖flatCoord ι x k‖) atTop (𝓝 0)
  apply tendsto_order.2
  constructor
  · intro r hr
    exact Filter.Eventually.of_forall fun k => hr.trans_le (norm_nonneg _)
  · intro ε hε
    have hx : Tendsto (fun j => ‖x.val j‖) atTop (𝓝 0) := x.property
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 hx).2 ε hε)
    let K := (Finset.univ : Finset (Σ j : Fin N, ι j.val)).sup
      (fun ji => Encodable.encode (⟨ji.1.val,ji.2⟩ : Sigma ι))
    apply eventually_atTop.2
    refine ⟨K+1,?_⟩
    intro k hk
    unfold flatCoord
    cases he : Encodable.decode₂ (Sigma ι) k with
    | none => simp [hε]
    | some ji =>
      have hcode := Encodable.decode₂_eq_some.mp he
      have hj : N ≤ ji.1 := by
        by_contra! hlt
        let p : Σ j : Fin N, ι j.val := ⟨⟨ji.1,hlt⟩,ji.2⟩
        have hh : Encodable.encode (⟨p.1.val,p.2⟩ : Sigma ι) ≤ K := Finset.le_sup (s:=Finset.univ) (f:=fun ji : Σ j : Fin N, ι j.val => Encodable.encode (⟨ji.1.val,ji.2⟩ : Sigma ι)) (Finset.mem_univ p)
        change Encodable.encode ji ≤ K at hh
        omega
      exact (norm_le_pi_norm (x.val ji.1) ji.2).trans_lt (hN ji.1 hj)

def flattenCZero (x : cZeroBlocks (E:=fun j => ι j → ℝ)) : ScalarCZero :=
  ⟨flattenLp ι x,flatten_vanishes ι x⟩

theorem flattenCZero_isometry : Isometry (flattenCZero ι) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (flattenLp ι x) (flattenLp ι y) = dist x.val y.val
  rw [dist_eq_norm,dist_eq_norm]
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro k
    change ‖flatCoord ι x k-flatCoord ι y k‖ ≤ _
    unfold flatCoord
    split
    · rename_i a h
      exact (norm_le_pi_norm (x.val a.1-y.val a.1) a.2).trans
        (lp.norm_apply_le_norm ENNReal.top_ne_zero (x.val-y.val) a.1)
    · simp
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro j
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (flattenLp ι x-flattenLp ι y)
      (Encodable.encode (⟨j,i⟩ : Sigma ι))
    change ‖flatCoord ι x _-flatCoord ι y _‖ ≤ _ at h
    rw [flatCoord_encoded,flatCoord_encoded] at h
    exact h
end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.flatCoord_encoded
#print axioms FarmerJohnson.IntegralBlock.flatCoord_bound
#print axioms FarmerJohnson.IntegralBlock.flatten_vanishes
#print axioms FarmerJohnson.IntegralBlock.flattenCZero_isometry
