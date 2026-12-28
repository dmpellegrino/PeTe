import FarmerJohnson.CKFiberLift
import FarmerJohnson.SamplingVectorLift
import FarmerJohnson.GeneralSummingExactNorm

/-! The exact finite pieces of the graph test construction. Geometric
graph existence is separate; the scalar comparison and vector equality
below use only the resulting finite tube-test data. -/
open scoped BigOperators NNReal
namespace FarmerJohnson.CK
open Sampling
noncomputable section

variable {S X Y I : Type*} [PseudoMetricSpace S] [NormedAddCommGroup X]
  [PseudoMetricSpace Y] [Fintype I]

/-- Finite sup-norm test package with equal fibers, exact label values,
scaled matching and vertical edge lengths, and uniform expansion. -/
structure FiberSupTest (lab : S → X) (c δ q : ℝ) where
  n : ℕ
  npos : 0 < n
  m : ℕ
  mpos : 0 < m
  F : (Fin n → ℝ) → X
  FLip : LipschitzWith 1 F
  Fzero : F 0 = 0
  point : S → Fin m → (Fin n → ℝ)
  point_value : ∀ x v, F (point x v) = lab x
  adj : S → Fin m → Fin m → Prop
  vertical : ∀ x v w, adj x v w → dist (point x v) (point x w) ≤ c*δ
  matching : S → S → (Fin m ≃ Fin m)
  horizontal : ∀ x y v, dist (point x v) (point y (matching x y v)) ≤ c*dist x y
  expansion : ∀ x (A : Finset (Fin m)), 2*A.card ≤ m →
    q*(A.card:ℝ) ≤ ((closedNbrs (adj x) A).card:ℝ)

def fiberErrorConstant (p q : ℝ) : ℝ :=
  2*Real.rpow (∑' k : ℕ, powerIncrement p k*(q^k)⁻¹) (1/p)

theorem fiberErrorConstant_nonneg (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    0 ≤ fiberErrorConstant p q := by
  unfold fiberErrorConstant
  have h : 0 ≤ ∑' k : ℕ, powerIncrement p k*(q^k)⁻¹ :=
    tsum_nonneg fun k => mul_nonneg (powerIncrement_nonneg p hp.le k) (by positivity)
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg h _)

variable {lab : S → X} {c δ q : ℝ}

def FiberSupTest.weights (P : FiberSupTest lab c δ q) (a : I → ℝ)
    (l : I × Fin P.m × Fin P.m) : ℝ :=
  liftWeight a (fun _ => uniformFiberMass (Fin P.m)) (fun _ => uniformFiberMass (Fin P.m)) l

def FiberSupTest.leftPoint (P : FiberSupTest lab c δ q) (u : I → S)
    (l : I × Fin P.m × Fin P.m) : Fin P.n → ℝ := P.point (u l.1) l.2.1

def FiberSupTest.rightPoint (P : FiberSupTest lab c δ q) (v : I → S)
    (l : I × Fin P.m × Fin P.m) : Fin P.n → ℝ := P.point (v l.1) l.2.2

omit [Fintype I] in
theorem FiberSupTest.weights_nonneg (P : FiberSupTest lab c δ q) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (l : I × Fin P.m × Fin P.m) : 0 ≤ P.weights a l :=
  liftWeight_nonneg a _ _ ha (fun _ v => uniformFiberMass_nonneg v)
    (fun _ v => uniformFiberMass_nonneg v) l

set_option maxHeartbeats 1500000 in
theorem fiber_test_scalar_bound (P : FiberSupTest lab c δ q) (hc : 0 < c) (hδ : 0 < δ)
    (hq : 1 < q) (u v : I → S) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (p : ℝ) (hp : 1 ≤ p)
    (h : (Fin P.n → ℝ) → ℝ) (hh : LipschitzWith 1 h) :
    weightedLp (P.weights a) p (fun l => h (P.leftPoint u l)-h (P.rightPoint v l)) ≤
      c*(Summing.ordinaryDenominator u v a p+
        2*(fiberErrorConstant p q*δ)*(∑ i, a i)^(1/p)) := by
  letI : Nonempty (Fin P.m) := ⟨⟨0,P.mpos⟩⟩
  let g (x : S) (v : Fin P.m) := h (P.point x v)/c
  have hp' : 0 < p := by linarith
  have hg (x y : S) (v w : Fin P.m) :
      |g x v-g y w| ≤ dist (P.point x v) (P.point y w)/c := by
    dsimp [g]
    rw [← sub_div,abs_div,abs_of_pos hc]
    apply div_le_div_of_nonneg_right _ hc.le
    simpa [Real.dist_eq] using hh.dist_le_mul (P.point x v) (P.point y w)
  have hgvert (x : S) (v w : Fin P.m) (hvw : P.adj x v w) : |g x v-g x w| ≤ δ :=
    (hg x x v w).trans ((div_le_iff₀ hc).mpr (by rw [mul_comm]; exact P.vertical x v w hvw))
  have hghoriz (x y : S) (w : Fin P.m) : |g x w-g y (P.matching x y w)| ≤ dist x y :=
    (hg x y w (P.matching x y w)).trans ((div_le_iff₀ hc).mpr
      (by rw [mul_comm]; exact P.horizontal x y w))
  let G (x : S) := fiberMean (g x)
  have hG : LipschitzWith 1 G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using fiber_mean_matching (g x) (g y) (P.matching x y)
      (dist x y) (hghoriz x y)
  have hBdd := Summing.scalarValues_bddAbove u v a ha p hp'.le
    (fun r => Real.rpow r (1/p)) (fun _ _ hx hxy => Real.rpow_le_rpow hx hxy (by positivity))
  have hmean : weightedLp a p (fun i => G (u i)-G (v i)) ≤ Summing.ordinaryDenominator u v a p :=
    le_csSup hBdd ⟨⟨G,hG⟩,rfl⟩
  have hosc (x : S) : Real.rpow (fiberMoment (g x) (fiberMean (g x)) p) (1/p) ≤ fiberErrorConstant p q*δ :=
    expander_fiber_oscillation (P.adj x) (g x) δ p q hδ hp hq (hgvert x)
      (fun A hA => P.expansion x A (by simpa using hA))
  have herror : 0 ≤ fiberErrorConstant p q*δ :=
    mul_nonneg (fiberErrorConstant_nonneg p q hp' (by linarith)) hδ.le
  have H := independent_fiber_comparison a ha u v g p (fiberErrorConstant p q*δ)
    (Summing.ordinaryDenominator u v a p) hp herror hmean hosc
  have he : (fun l : I × Fin P.m × Fin P.m => h (P.leftPoint u l)-h (P.rightPoint v l)) =
      fun l => c*(g (u l.1) l.2.1-g (v l.1) l.2.2) := by
    funext l
    dsimp [FiberSupTest.leftPoint,FiberSupTest.rightPoint,g]
    field_simp
  rw [he,weightedLp_scale (P.weights a) (P.weights_nonneg a ha) p c hp' hc.le]
  exact mul_le_mul_of_nonneg_left H hc.le

theorem fiber_test_denominator_le (P : FiberSupTest lab c δ q) (hc : 0 < c)
    (hδ : 0 < δ) (hq : 1 < q) (u v : I → S) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (p : ℝ) (hp : 1 ≤ p) :
    Summing.ordinaryDenominator (P.leftPoint u) (P.rightPoint v) (P.weights a) p ≤
      c*(Summing.ordinaryDenominator u v a p+
        2*(fiberErrorConstant p q*δ)*(∑ i, a i)^(1/p)) := by
  apply csSup_le (Summing.scalarValues_nonempty _ _ _ _ _)
  rintro _ ⟨h,rfl⟩
  exact fiber_test_scalar_bound P hc hδ hq u v a ha p hp h.val h.property

theorem fiber_test_numerator_eq (P : FiberSupTest lab c δ q) (T : X → Y)
    (u v : I → S) (a : I → ℝ) (p : ℝ) :
    Summing.poweredNumerator (T ∘ P.F) (P.leftPoint u) (P.rightPoint v) (P.weights a) p =
      Summing.poweredNumerator (T ∘ lab) u v a p := by
  letI : Nonempty (Fin P.m) := ⟨⟨0,P.mpos⟩⟩
  unfold Summing.poweredNumerator
  calc
    _ = expect (P.weights a) (fun l => Real.rpow (dist (T (lab (u l.1))) (T (lab (v l.1)))) p) := by
      unfold expect
      apply Finset.sum_congr rfl
      intro l _
      simp [FiberSupTest.leftPoint,FiberSupTest.rightPoint,P.point_value]
    _ = _ := lift_expect_constant a _ _
      (fun _ => uniformFiberMass_sum) (fun _ => uniformFiberMass_sum)
      (fun i => Real.rpow (dist (T (lab (u i))) (T (lab (v i)))) p)

theorem fiber_test_admissible_bound (P : FiberSupTest lab c δ q) (T : X → Y)
    (hc : 0 < c) (hδ : 0 < δ) (hq : 1 < q) (u v : I → S) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (p K : ℝ) (hp : 1 ≤ p) (hK : 0 ≤ K)
    (hT : Summing.Admissible (T ∘ P.F) p K) :
    Real.rpow (Summing.poweredNumerator (T ∘ lab) u v a p) (1/p) ≤
      K*c*(Summing.ordinaryDenominator u v a p+
        2*(fiberErrorConstant p q*δ)*(∑ i, a i)^(1/p)) := by
  have H := admissible_fintype (T ∘ P.F) p K hT (P.leftPoint u) (P.rightPoint v)
    (P.weights a) (P.weights_nonneg a ha)
  rw [fiber_test_numerator_eq P T u v a p] at H
  calc
    _ ≤ _ := H
    _ ≤ K*(c*(Summing.ordinaryDenominator u v a p+
      2*(fiberErrorConstant p q*δ)*(∑ i, a i)^(1/p))) :=
      mul_le_mul_of_nonneg_left (fiber_test_denominator_le P hc hδ hq u v a ha p hp) hK
    _ = _ := by ring

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.fiberErrorConstant_nonneg
#print axioms FarmerJohnson.CK.fiber_test_scalar_bound
#print axioms FarmerJohnson.CK.fiber_test_denominator_le
#print axioms FarmerJohnson.CK.fiber_test_numerator_eq
#print axioms FarmerJohnson.CK.fiber_test_admissible_bound
