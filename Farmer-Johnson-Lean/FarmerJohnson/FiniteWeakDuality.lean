import FarmerJohnson.BoxDualNorm
import FarmerJohnson.LinearRecoveryUpper
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Exact finite weak duality: the synthesis operator from the
conjugate ℓq space has operator norm equal to the weak p-norm,
including the p=1, q=∞ endpoint. -/
noncomputable section
open scoped BigOperators ENNReal NNReal
namespace FarmerJohnson.LinearRecovery
open LatticeVector BoxDualNorm

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def coeffNorm (c : Fin n → ℝ) (p : ℝ) : ℝ :=
  (∑ i, |c i|^p)^(1/p)

def synthesisLinear (q : ℝ≥0∞) [Fact (1≤q)] (x : Fin n → X) : Vec q (Fin n) →ₗ[ℝ] X where
  toFun z := ∑ i, z i • x i
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact add_smul _ _ _
  map_smul' r a := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_smul _ _ _

def synthesis (q : ℝ≥0∞) [Fact (1≤q)] (x : Fin n → X) : Vec q (Fin n) →L[ℝ] X :=
  LinearMap.toContinuousLinearMap (synthesisLinear q x)

theorem synthesis_apply (q : ℝ≥0∞) [Fact (1≤q)] (x : Fin n → X) (z : Vec q (Fin n)) :
    synthesis q x z = ∑ i, z i • x i := rfl

/-- The maximizing vector in finite Hölder duality. -/
theorem coeff_dual_witness_finite (q : ℝ≥0∞) [Fact (1≤q)] (p : ℝ)
    (hpq : p.HolderConjugate q.toReal) (c : Fin n → ℝ) :
    ∃ z : Vec q (Fin n), ‖z‖ ≤ 1 ∧ (∑ i, c i*z i)=coeffNorm c p := by
  let f : Fin n → ℝ≥0 := fun i => ⟨|c i|,abs_nonneg _⟩
  obtain ⟨g,hg,hfg⟩ := (NNReal.isGreatest_Lp Finset.univ f hpq).1
  have hg' : (∑ i, (g i:ℝ)^q.toReal) ≤ 1 := by exact_mod_cast hg
  let z : Vec q (Fin n) := vec q (fun i => signed (c i) (g i:ℝ))
  have hz : ‖z‖≤1 := by
    rw [PiLp.norm_eq_sum hpq.symm.pos]
    have he : (∑ i, ‖z i‖^q.toReal)=(∑ i, (g i:ℝ)^q.toReal) := by
      apply Finset.sum_congr rfl
      intro i hi
      change |signed (c i) (g i:ℝ)|^q.toReal=(g i:ℝ)^q.toReal
      rw [signed_abs _ _ (g i).coe_nonneg]
    rw [he]
    exact Real.rpow_le_one (by positivity) hg' (by positivity)
  refine ⟨z,hz,?_⟩
  have hfg' : (∑ i, |c i| * (g i:ℝ)) = coeffNorm c p := by
    have hfgR := congrArg (fun a : ℝ≥0 => (a:ℝ)) hfg
    simpa [f, coeffNorm,NNReal.coe_sum,NNReal.coe_rpow,NNReal.coe_mul] using hfgR
  rw [← hfg']
  apply Finset.sum_congr rfl
  intro i hi
  exact signed_mul _ _

/-- Endpoint maximizing vector, with signs of the coefficients. -/
theorem coeff_dual_witness_infty (c : Fin n → ℝ) :
    ∃ z : Vec ∞ (Fin n), ‖z‖≤1 ∧ (∑ i, c i*z i)=coeffNorm c 1 := by
  let z : Vec ∞ (Fin n) := vec ∞ (fun i => signed (c i) 1)
  refine ⟨z,?_,?_⟩
  · rw [PiLp.norm_eq_ciSup]
    by_cases hn : n=0
    · subst n
      simp
    · haveI : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
      apply ciSup_le
      intro i
      change |signed (c i) 1|≤1
      rw [signed_abs _ _ zero_le_one]
  · simp only [coeffNorm,Real.rpow_one,div_one]
    apply Finset.sum_congr rfl
    intro i hi
    change c i*signed (c i) 1=|c i|
    rw [signed_mul,mul_one]

theorem coeff_dual_bound_finite (q : ℝ≥0∞) [Fact (1≤q)] (p : ℝ)
    (hpq : p.HolderConjugate q.toReal) (c : Fin n → ℝ) (z : Vec q (Fin n)) :
    |∑ i, c i*z i| ≤ coeffNorm c p*‖z‖ := by
  calc
    _ ≤ ∑ i, |c i*z i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |z i| := by simp only [abs_mul]
    _ ≤ _ := by
      have h := Real.inner_le_Lp_mul_Lq Finset.univ (fun i => |c i|) (fun i => |z i|) hpq
      rw [PiLp.norm_eq_sum hpq.symm.pos]
      simpa only [abs_abs,Real.norm_eq_abs,coeffNorm] using h

theorem coeff_dual_bound_infty (c : Fin n → ℝ) (z : Vec ∞ (Fin n)) :
    |∑ i, c i*z i|≤coeffNorm c 1*‖z‖ := by
  calc
    _ ≤ ∑ i, |c i*z i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |z i| := by simp only [abs_mul]
    _ ≤ ∑ i, |c i| * ‖z‖ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (show |z i|≤‖z‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_mul,coeffNorm,Real.rpow_one,div_one]

theorem weakValues_bddAbove (x : Fin n → X) (p : ℝ) (hp : 0 < p) :
    BddAbove (weakValues x p) := by
  refine ⟨(∑ i, ‖x i‖^p)^(1/p),?_⟩
  rintro _ ⟨L,rfl⟩
  change (∑ i, |L.val (x i)|^p)^(1/p) ≤ (∑ i, ‖x i‖^p)^(1/p)
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply Finset.sum_le_sum
  intro i hi
  apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
  rw [← Real.norm_eq_abs]
  exact (L.val.le_opNorm (x i)).trans (mul_le_of_le_one_left (norm_nonneg _) L.property)

theorem weakNorm_nonneg (x : Fin n → X) (p : ℝ) (hp : 0 < p) : 0 ≤ weakNorm x p := by
  have hi : (∑ i, |(0 : X →L[ℝ] ℝ) (x i)|^p)^(1/p) ∈ weakValues x p :=
    ⟨⟨0,by simp⟩,rfl⟩
  exact (by positivity : 0 ≤ (∑ i, |(0 : X →L[ℝ] ℝ) (x i)|^p)^(1/p)).trans
    (le_csSup (weakValues_bddAbove x p hp) hi)

/-- Apply a functional to the synthesis sum. -/
theorem functional_synthesis (q : ℝ≥0∞) [Fact (1≤q)] (x : Fin n → X)
    (L : X →L[ℝ] ℝ) (z : Vec q (Fin n)) :
    L (synthesis q x z)=∑ i, L (x i)*z i := by
  rw [synthesis_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,smul_eq_mul,mul_comm]

/-- Abstract dual witness and bound imply exact equality of the
synthesis norm with the weak p-norm by Hahn–Banach. -/
theorem synthesis_norm_eq_of_duality (q : ℝ≥0∞) [Fact (1≤q)] (x : Fin n → X)
    (p : ℝ) (hp : 0 < p)
    (hbound : ∀ (c : Fin n → ℝ) (z : Vec q (Fin n)), |∑ i, c i*z i| ≤ coeffNorm c p*‖z‖)
    (hwitness : ∀ c : Fin n → ℝ, ∃ z : Vec q (Fin n), ‖z‖≤1 ∧ (∑ i, c i*z i)=coeffNorm c p) :
    ‖synthesis q x‖=weakNorm x p := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (weakNorm_nonneg x p hp)
    intro z
    obtain ⟨L,hL,hLz⟩ := exists_dual_vector'' ℝ (synthesis q x z)
    change L (synthesis q x z)=‖synthesis q x z‖ at hLz
    have h := hbound (fun i => L (x i)) z
    rw [← functional_synthesis q x L z,hLz,abs_of_nonneg (norm_nonneg _)] at h
    have hcoeff : coeffNorm (fun i => L (x i)) p ≤ weakNorm x p :=
      le_csSup (weakValues_bddAbove x p hp) ⟨⟨L,hL⟩,rfl⟩
    exact h.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
  · unfold weakNorm
    apply csSup_le
    · exact ⟨_,⟨⟨0,by simp⟩,rfl⟩⟩
    · rintro _ ⟨L,rfl⟩
      obtain ⟨z,hz,hval⟩ := hwitness (fun i => L.val (x i))
      change coeffNorm (fun i => L.val (x i)) p ≤ ‖synthesis q x‖
      rw [← hval,← functional_synthesis q x L.val z]
      calc
        _ ≤ ‖L.val (synthesis q x z)‖ := le_abs_self _
        _ ≤ ‖synthesis q x z‖ := (L.val.le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) L.property)
        _ ≤ ‖synthesis q x‖*‖z‖ := (synthesis q x).le_opNorm _
        _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hz

theorem synthesis_norm_eq_weakNorm_finite (q : ℝ≥0∞) [Fact (1≤q)] (x : Fin n → X)
    (p : ℝ) (hpq : p.HolderConjugate q.toReal) :
    ‖synthesis q x‖=weakNorm x p :=
  synthesis_norm_eq_of_duality q x p hpq.pos
    (coeff_dual_bound_finite q p hpq) (coeff_dual_witness_finite q p hpq)

theorem synthesis_norm_eq_weakNorm_infty (x : Fin n → X) :
    ‖synthesis ∞ x‖=weakNorm x 1 :=
  synthesis_norm_eq_of_duality ∞ x 1 zero_lt_one coeff_dual_bound_infty coeff_dual_witness_infty

end FarmerJohnson.LinearRecovery
end

#print axioms FarmerJohnson.LinearRecovery.synthesis_apply
#print axioms FarmerJohnson.LinearRecovery.coeff_dual_witness_finite
#print axioms FarmerJohnson.LinearRecovery.coeff_dual_witness_infty
#print axioms FarmerJohnson.LinearRecovery.coeff_dual_bound_finite
#print axioms FarmerJohnson.LinearRecovery.coeff_dual_bound_infty
#print axioms FarmerJohnson.LinearRecovery.weakNorm_nonneg
#print axioms FarmerJohnson.LinearRecovery.synthesis_norm_eq_weakNorm_finite
#print axioms FarmerJohnson.LinearRecovery.synthesis_norm_eq_weakNorm_infty
