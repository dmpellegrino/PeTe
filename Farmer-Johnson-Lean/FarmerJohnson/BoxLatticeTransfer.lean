import FarmerJohnson.BoxLimitRecovery
import FarmerJohnson.OrdinaryCubeLinearComp
import FarmerJohnson.ZZZZZZZZLatticeRecovery
import FarmerJohnson.BoxSegments
import FarmerJohnson.ScalarInfExtension

/-! Exact lattice-box vector numerator and extension of all scalar
lattice contractions to the ambient ℓq geometry. -/
noncomputable section
open scoped BigOperators ENNReal

namespace FarmerJohnson.Summing
variable {α β J : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] [Fintype J]

theorem admissible_on_fintype (S : α → β) (p C : ℝ) (hS : Admissible S p C)
    (x y : J → α) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (poweredNumerator S x y a p)^(1/p) ≤ C*ordinaryDenominator x y a p := by
  let e := Fintype.equivFin J
  have h := hS (Fintype.card J) (x ∘ e.symm) (y ∘ e.symm) (a ∘ e.symm) (fun i => ha _)
  have hn : poweredNumerator S (x ∘ e.symm) (y ∘ e.symm) (a ∘ e.symm) p =
      poweredNumerator S x y a p := by
    unfold poweredNumerator
    exact Equiv.sum_comp e.symm (fun j => a j * Real.rpow (dist (S (x j)) (S (y j))) p)
  have hs (g : α → ℝ) : poweredScalarSum (x ∘ e.symm) (y ∘ e.symm) (a ∘ e.symm) p g =
      poweredScalarSum x y a p g := by
    unfold poweredScalarSum
    exact Equiv.sum_comp e.symm (fun j => a j * Real.rpow |g (x j)-g (y j)| p)
  have hd : ordinaryDenominator (x ∘ e.symm) (y ∘ e.symm) (a ∘ e.symm) p =
      ordinaryDenominator x y a p := by
    unfold ordinaryDenominator scalarValues
    apply congrArg sSup
    apply congrArg Set.range
    funext g
    rw [hs]
  change (poweredNumerator S (x ∘ e.symm) (y ∘ e.symm) (a ∘ e.symm) p)^(1/p) ≤
    C*ordinaryDenominator (x ∘ e.symm) (y ∘ e.symm) (a ∘ e.symm) p at h
  rwa [hn,hd] at h
end FarmerJohnson.Summing

namespace FarmerJohnson.BoxLatticeTransfer
open LatticeVector LatticeSampling BoxSegments LinearRecovery Summing WeightedInterpolation
open IntegralExtension

variable (d L h : ℕ) (q : ℝ≥0∞) [Fact (1≤q)]

def boxCoords (d L : ℕ) (a : Fin d → Fin (L+1)) (j : Fin d) : ℕ := (a j).val

abbrev BoxLabel := Label (boxCoords d L) q

def startLabel (t : Tests d L h) : BoxLabel d L q :=
  ⟨fun j => ⟨start d L h t.1 t.2 j,Nat.lt_succ_of_le ((start_bound d L h t.1 t.2 j).le)⟩⟩

def finishLabel (t : Tests d L h) : BoxLabel d L q :=
  ⟨fun j => ⟨finish d L h t.1 t.2 j,Nat.lt_succ_of_le (finish_bound d L h t.1 t.2 j)⟩⟩

variable [Nonempty (Fin d)]

instance : Nonempty (BoxLabel d L q) := ⟨⟨fun _ => 0⟩⟩

omit [Fact (1≤q)] [Nonempty (Fin d)] in
theorem target_startLabel (t : Tests d L h) :
    target (boxCoords d L) q (startLabel d L h q t)=startPoint d L h q t.1 t.2 := rfl

omit [Fact (1≤q)] [Nonempty (Fin d)] in
theorem target_finishLabel (t : Tests d L h) :
    target (boxCoords d L) q (finishLabel d L h q t)=finishPoint d L h q t.1 t.2 := rfl

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [Nonempty (Fin d)] in
theorem synthesis_single_coordinate (x : Fin d → X) (i : Fin d) (r : ℝ) :
    synthesis q x (vec q (fun j => if j=i then r else 0)) = r • x i := by
  rw [synthesis_apply,Finset.sum_eq_single i]
  · change (if i=i then r else 0) • x i = r • x i
    simp
  · intro j hj hji
    change (if j=i then r else 0) • x j = 0
    simp [hji]
  · simp

omit [Nonempty (Fin d)] in
/-- Every vector test is exactly h times its corresponding vector. -/
theorem vector_pair_dist (U : X →L[ℝ] Y) (x : Fin d → X) (t : Tests d L h) :
    dist ((U.comp (synthesis q x) ∘ target (boxCoords d L) q) (startLabel d L h q t))
      ((U.comp (synthesis q x) ∘ target (boxCoords d L) q) (finishLabel d L h q t)) =
    (h:ℝ)*‖U (x t.1)‖ := by
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,target_startLabel,target_finishLabel]
  rw [dist_comm,dist_eq_norm,← map_sub,← map_sub,point_difference,
    synthesis_single_coordinate,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]

omit [Nonempty (Fin d)] in
/-- Exact normalization h λ^(1/p) of the vector test numerator. -/
theorem vector_test_root_eq (U : X →L[ℝ] Y) (x : Fin d → X) (p : ℝ) (hp : 0 < p)
    (hh : 0<h) (hL : h≤L) :
    (poweredNumerator (U.comp (synthesis q x) ∘ target (boxCoords d L) q)
      (startLabel d L h q) (finishLabel d L h q) (fun _ => mass d L) p)^(1/p) =
      (h:ℝ)*(1-(h:ℝ)/L)^(1/p)*linearNumerator U x p := by
  have hLpos : (0:ℝ)<L := by exact_mod_cast hh.trans_le hL
  have hlam : 0≤1-(h:ℝ)/L :=
    sub_nonneg.mpr ((div_le_one hLpos).mpr (by exact_mod_cast hL))
  have heq : poweredNumerator (U.comp (synthesis q x) ∘ target (boxCoords d L) q)
      (startLabel d L h q) (finishLabel d L h q) (fun _ => mass d L) p =
      ((h:ℝ)^p*(1-(h:ℝ)/L)) * ∑ i, ‖U (x i)‖^p := by
    unfold poweredNumerator
    simp_rw [vector_pair_dist d L h q U x]
    change (∑ t : Tests d L h, mass d L*((h:ℝ)*‖U (x t.1)‖)^p) = _
    rw [Fintype.sum_sigma,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Real.mul_rpow (Nat.cast_nonneg h) (norm_nonneg _)]
    rw [← Finset.sum_mul, direction_mass d L h (hh.trans_le hL) hL]
    ring
  rw [heq]
  change (((h:ℝ)^p*(1-(h:ℝ)/L)) * ∑ i, ‖U (x i)‖^p)^(1/p) =
    (h:ℝ)*(1-(h:ℝ)/L)^(1/p)*(∑ i, ‖U (x i)‖^p)^(1/p)
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg h) _) hlam) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg h) _) hlam,
    ← Real.rpow_mul (Nat.cast_nonneg h),mul_one_div_cancel hp.ne',Real.rpow_one]

omit [Nonempty (Fin d)] in
theorem extend_label_scalar (g : BoxLabel d L q → ℝ) (hg : LipschitzWith 1 g) :
    ∃ G : Vec q (Fin d) → ℝ, LipschitzWith 1 G ∧
      ∀ a : BoxLabel d L q, G (target (boxCoords d L) q a)=g a := by
  have h (a b : BoxLabel d L q) : |g a-g b| ≤ 1*dist (target (boxCoords d L) q a)
      (target (boxCoords d L) q b) := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul,label_dist] using hg.dist_le_mul a b
  let G := mcInf (target (boxCoords d L) q) g 1
  refine ⟨G,LipschitzWith.of_dist_le_mul (fun a b => ?_),?_⟩
  · simpa only [G,Real.dist_eq,NNReal.coe_one] using
      mcInf_lipschitz_diff (target (boxCoords d L) q) g 1 zero_le_one h a b
  · intro a
    exact mcInf_extends (target (boxCoords d L) q) g 1 zero_le_one h a

def GlobalBoxScalarBound (p R : ℝ) : Prop :=
  ∀ G : Vec q (Fin d) → ℝ, LipschitzWith 1 G →
    (∑ t : Tests d L h, mass d L *
      |G (finishPoint d L h q t.1 t.2)-G (startPoint d L h q t.1 t.2)|^p)^(1/p) ≤ R

omit [Nonempty (Fin d)] in
theorem ordinaryDenominator_le_global_scalar (p R : ℝ)
    (hglob : GlobalBoxScalarBound d L h q p R) :
    ordinaryDenominator (startLabel d L h q) (finishLabel d L h q) (fun _ => mass d L) p ≤ R := by
  unfold ordinaryDenominator
  apply csSup_le (scalarValues_nonempty _ _ _ _ _)
  rintro _ ⟨g,rfl⟩
  obtain ⟨G,hG,he⟩ := extend_label_scalar d L q g.val g.property
  have hglobal := hglob G hG
  change (∑ t : Tests d L h, mass d L *
    |g.val (startLabel d L h q t)-g.val (finishLabel d L h q t)|^p)^(1/p) ≤ R
  have hs : (∑ t : Tests d L h, mass d L *
      |g.val (startLabel d L h q t)-g.val (finishLabel d L h q t)|^p) =
      ∑ t : Tests d L h, mass d L *
        |G (finishPoint d L h q t.1 t.2)-G (startPoint d L h q t.1 t.2)|^p := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [← he (startLabel d L h q t),← he (finishLabel d L h q t),
      target_startLabel,target_finishLabel,abs_sub_comm]
  rw [hs]
  exact hglobal

theorem lattice_box_numerical (U : X →L[ℝ] Y) (x : Fin d → X) (p K R : ℝ)
    (hp : 1≤p) (hK : 0≤K) (hh : 0<h) (hL : h≤L)
    (hOrd : ∀ k : ℕ, OrdinaryCubePoweredBound (Fin k) U.toLinearMap p (K^p))
    (hglob : GlobalBoxScalarBound d L h q p R) :
    (h:ℝ)*(1-(h:ℝ)/L)^(1/p)*linearNumerator U x p ≤ K*‖synthesis q x‖*R := by
  have hp0 : 0<p := lt_of_lt_of_le zero_lt_one hp
  letI : NeZero (2*L) := ⟨by omega⟩
  have hOrd' (k : ℕ) :
      OrdinaryCubePoweredBound (Fin k) (U.comp (synthesis q x)).toLinearMap p ((K*‖synthesis q x‖)^p) :=
    ordinaryCubePoweredBound_comp U.toLinearMap (synthesis q x) p K hp0 hK (hOrd k)
  have hLA := lattice_admissible_of_ordinary_cube_bound (boxCoords d L) L q
    (U.comp (synthesis q x)) (fun a j => Nat.le_of_lt_succ (a j).isLt)
    p (K*‖synthesis q x‖) hp (mul_nonneg hK (norm_nonneg _)) hOrd'
  have had := admissible_on_fintype _ _ _ hLA (startLabel d L h q) (finishLabel d L h q)
    (fun _ => mass d L) (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [vector_test_root_eq d L h q U x p hp0 hh hL] at had
  exact had.trans (mul_le_mul_of_nonneg_left (ordinaryDenominator_le_global_scalar d L h q p R hglob)
    (mul_nonneg hK (norm_nonneg _)))

end FarmerJohnson.BoxLatticeTransfer
end

#print axioms FarmerJohnson.Summing.admissible_on_fintype
#print axioms FarmerJohnson.BoxLatticeTransfer.vector_pair_dist
#print axioms FarmerJohnson.BoxLatticeTransfer.vector_test_root_eq
#print axioms FarmerJohnson.BoxLatticeTransfer.extend_label_scalar
#print axioms FarmerJohnson.BoxLatticeTransfer.ordinaryDenominator_le_global_scalar
#print axioms FarmerJohnson.BoxLatticeTransfer.lattice_box_numerical
