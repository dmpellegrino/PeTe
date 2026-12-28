import FarmerJohnson.CKLiftConnected
import FarmerJohnson.CKFiberTest
open scoped ENat
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

def walkWeight (w : V → V → ℝ) : {a b : V} → G.Walk a b → ℝ
  | _, _, .nil => 0
  | _, _, .cons' a b _ _ p => w a b + walkWeight w p

theorem walkWeight_lower (w : V → V → ℝ) (ε : ℝ)
    (he : ∀ a b, G.Adj a b → ε ≤ w a b) {a b : V} (p : G.Walk a b) :
    (p.length : ℝ)*ε ≤ walkWeight w p := by
  induction p with
  | nil => simp [walkWeight]
  | @cons u v z h p ih =>
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one,walkWeight]
    linarith [he u v h]

theorem walkWeight_ge_dist {S : Type*} [PseudoMetricSpace S] (lab : V → S)
    (w : V → V → ℝ) (hw : ∀ a b, G.Adj a b → dist (lab a) (lab b) ≤ w a b)
    {a b : V} (p : G.Walk a b) : dist (lab a) (lab b) ≤ walkWeight w p := by
  induction p with
  | nil => simp [walkWeight]
  | @cons u v z h p ih =>
    exact (dist_triangle (lab u) (lab v) (lab z)).trans (add_le_add (hw u v h) ih)

theorem walkWeight_gt_of_egirth (w : V → V → ℝ) (ε D : ℝ) (he : 0<ε)
    (hm : ℕ) (hd : D < (hm:ℝ)*ε) (hg : (hm:ℕ∞) < G.egirth)
    (hw : ∀ a b, G.Adj a b → ε ≤ w a b) {a : V} (p : G.Walk a a)
    (hp : p.IsCycle) : D < walkWeight w p := by
  have hle : (hm:ℕ∞) ≤ (p.length:ℕ∞) :=
    SimpleGraph.le_egirth.mp hg.le a p hp
  have hnat : hm ≤ p.length := by exact_mod_cast hle
  have hr : (hm:ℝ) ≤ (p.length:ℝ) := by exact_mod_cast hnat
  exact hd.trans_le ((mul_le_mul_of_nonneg_right hr he.le).trans (walkWeight_lower w ε hw p))

variable {S : Type*} [MetricSpace S] {n : ℕ}

def liftWeight (δ : ℝ) (a b : LiftVertex S n) : ℝ := by
  classical
  exact
  if a.1 = b.1 then δ else dist a.1 b.1

theorem liftWeight_symm (δ : ℝ) (a b : LiftVertex S n) :
    liftWeight δ a b = liftWeight δ b a := by
  by_cases h : a.1 = b.1
  · unfold liftWeight; rw [if_pos h, if_pos h.symm]
  · unfold liftWeight; rw [if_neg h, if_neg (Ne.symm h)]; exact dist_comm _ _

theorem liftWeight_ge (δ ε : ℝ) (hδ : ε ≤ δ)
    (hS : ∀ x y : S, x ≠ y → ε ≤ dist x y) (a b : LiftVertex S n) :
    ε ≤ liftWeight δ a b := by
  by_cases h : a.1 = b.1
  · simpa [liftWeight,h] using hδ
  · simpa [liftWeight,h] using hS a.1 b.1 h

theorem liftWeight_ge_label (δ : ℝ) (hδ : 0≤δ) (a b : LiftVertex S n) :
    dist a.1 b.1 ≤ liftWeight δ a b := by
  by_cases h : a.1 = b.1
  · simp [liftWeight,h,hδ]
  · simp [liftWeight,h]

theorem lift_cycle_weight_gt (P : PermutationLift S n) (δ ε D : ℝ)
    (he : 0<ε) (hδ : ε ≤ δ) (hS : ∀ x y : S, x ≠ y → ε ≤ dist x y)
    (m : ℕ) (hd : D < (m:ℝ)*ε) (hg : (m:ℕ∞) < (liftGraph n P).egirth)
    {a : LiftVertex S n} (p : (liftGraph n P).Walk a a) (hp : p.IsCycle) :
    D < walkWeight (liftWeight δ) p :=
  walkWeight_gt_of_egirth _ ε D he m hd hg (fun a b _ => liftWeight_ge δ ε hδ hS a b) p hp
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.walkWeight_lower
#print axioms FarmerJohnson.CK.walkWeight_ge_dist
#print axioms FarmerJohnson.CK.walkWeight_gt_of_egirth
#print axioms FarmerJohnson.CK.liftWeight_symm
#print axioms FarmerJohnson.CK.liftWeight_ge
#print axioms FarmerJohnson.CK.liftWeight_ge_label
#print axioms FarmerJohnson.CK.lift_cycle_weight_gt
