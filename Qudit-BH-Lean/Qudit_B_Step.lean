import Qudit_B_Joint
import Qudit_B_Hadamard
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditStep
open Classical QuditLemma61 QuditAmplification QuditTensorTwo QuditHadamard
noncomputable section
local notation "L(" I ")" => Sum2 I ℂ
local notation "Op(" I ")" => (L(I) →L[ℂ] L(I))
variable {I J R K : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
set_option maxHeartbeats 700000

def site (i : I) (X : Op(K)) : Op(I → K) :=
  (QuditTensorPi.tensorPi_exists K I (fun j => if j=i then X else 1)).choose

omit [Fintype K] in
theorem site_entry (i : I) (X : Op(K)) (x y : I → K) :
    site i X (e y) x = ∏ j, (if j=i then X else 1) (e (y j)) (x j) := by
  simpa only [site,inner_e] using
    (QuditTensorPi.tensorPi_exists K I (fun j => if j=i then X else 1)).choose_spec x y

omit [Fintype K] in
theorem split_entry (i : I) (X : Op(K)) (x y : I → K) :
    site i X (e y) x = X (e (y i)) (x i) *
       ∏ j ∈ Finset.univ.erase i, e (y j) (x j) := by
  rw [site_entry,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [if_neg (Finset.mem_erase.mp hj).1]
  rfl

omit [Fintype R] [Fintype K] in
theorem linear_step (i : I) (H : J → Op(K)) (t : J → ℝ) (P : Op(R)) :
    (∑ a, t a • tensor₂ (site i (H a)) P) =
      tensor₂ (site i (∑ a, t a • H a)) P := by
  apply clm_ext_e
  rintro ⟨y,r⟩
  ext ⟨x,s⟩
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,tensor₂_coord,split_entry,
    Finset.sum_mul,Complex.real_smul,mul_assoc]

omit [Fintype K] in
theorem sum_sa (H : J → Op(K)) (hs : ∀ j, (H j)† = H j) (t : J → ℝ) :
    (∑ a, t a • H a)† = ∑ a, t a • H a := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Complex.coe_smul (t a), map_smulₛₗ,hs,Complex.conj_ofReal]

def nextFamily (H : J → Op(K)) (A : I → I → ℝ) (P : I → Op(R))
    (p : I × J) : Op((I → K) × R) :=
  tensor₂ (site p.1 (H p.2)) (combine A P p.1)

def Bound (P : I → Op(R)) (C : ℝ) : Prop :=
  ∀ t : I → ℝ, ‖∑ i, t i • P i‖ ≤ C * Real.sqrt (∑ i, t i ^ 2)

theorem next_bound [Nonempty K] (H : J → Op(K)) (hs : ∀ j, (H j)† = H j)
    {D : ℝ} (hd : 0 ≤ D) (hl : Bound H D) {d : ℕ}
    (A : I → I → ℝ) (ha : Flat A) (P : I → Op(R)) (hp : Bound P (D^d)) :
    Bound (nextFamily H A P) (D^(d+1)) := by
  intro t
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [nextFamily]
  have h (i : I) := linear_step i H (fun j => t (i,j)) (combine A P i)
  simp_rw [h]
  exact QuditJoint.tensor_step (fun i => ∑ j, t (i,j) • H j)
    (fun i => site i (∑ j, t (i,j) • H j))
    (fun i => sum_sa H hs (fun j => t (i,j)))
    (fun i => site_entry i _) hd d (combine A P)
    (combine_bound ha P _ hp) (fun i j => t (i,j)) (fun i => hl (fun j => t (i,j)))

structure Stage where
  index : Type
  space : Type
  fi : Fintype index
  fr : Fintype space
  family : index → Op(space)

attribute [instance] Stage.fi Stage.fr

def initial (H : J → Op(K)) : Stage := ⟨J,K,inferInstance,inferInstance,H⟩
def advance (H : J → Op(K)) (s : Stage) (A : s.index → s.index → ℝ) : Stage :=
  ⟨s.index × J,(s.index → K) × s.space,inferInstance,inferInstance,
    nextFamily H A s.family⟩

inductive Built (H : J → Op(K)) : ℕ → Stage → Prop
| first : Built H 1 (initial H)
| more {d : ℕ} {s : Stage} (old : Built H d s) (A : s.index → s.index → ℝ)
    (flat : Flat A) : Built H (d+1) (advance H s A)

theorem size {H : J → Op(K)} {d : ℕ} {s : Stage} (hs : Built H d s) :
    Fintype.card s.index = (Fintype.card J)^d := by
  induction hs with
  | first => rw [pow_one]; rfl
  | @more d s old A flat ih =>
    change Fintype.card (s.index × J) = _
    rw [Fintype.card_prod,ih,pow_succ]

theorem build (H : J → Op(K)) (hq : ∃ m : ℕ, Fintype.card J = 2^m) (d : ℕ) :
    ∃ s, Built H (d+1) s := by
  induction d with
  | zero => exact ⟨_,Built.first⟩
  | succ d ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨A,ha⟩ := level_matrix hq (d+1)
    let e : s.index ≃ Fin (Fintype.card J ^ (d+1)) :=
      Fintype.equivOfCardEq ((size hs).trans (Fintype.card_fin _).symm)
    refine ⟨_,Built.more hs (fun i j => A (e i) (e j)) ?_⟩
    constructor
    · intro i j
      rw [Fintype.card_congr e]
      exact ha.entry _ _
    intro x
    have r (i) : mix (fun i j => A (e i) (e j)) x i =
        mix A (x ∘ e.symm) (e i) :=
      Fintype.sum_equiv e _ _ (fun j => by simp)
    simp_rw [r]
    rw [Equiv.sum_comp e (fun i => mix A (x ∘ e.symm) i ^ 2),ha.energy]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

theorem all_bounds [Nonempty K] (H : J → Op(K)) (hs : ∀ j, (H j)† = H j)
    {D : ℝ} (hd : 0 ≤ D) (hl : Bound H D) {d : ℕ} {s : Stage} (b : Built H d s) :
    Bound s.family (D^d) := by
  induction b with
  | first => rw [pow_one]; exact hl
  | @more d s old A flat ih => exact next_bound H hs hd hl A flat s.family ih

theorem final_bound [Nonempty K] [Nonempty J] (H : J → Op(K)) (hs : ∀ j, (H j)† = H j)
    {D : ℝ} (hd : 0 ≤ D) (hl : Bound H D) {d : ℕ} {s : Stage} (b : Built H d s) :
    ‖∑ i, (Real.sqrt (Fintype.card J ^ d : ℕ))⁻¹ • s.family i‖ ≤ D^d := by
  haveI : Nonempty s.index := Fintype.card_pos_iff.mp (by rw [size b]; exact pow_pos Fintype.card_pos _)
  rw [← size b]
  exact flat_sum_bound s.family _ (all_bounds H hs hd hl b)

#print axioms next_bound
#print axioms size
#print axioms build
#print axioms all_bounds
#print axioms final_bound
end
end QuditStep
