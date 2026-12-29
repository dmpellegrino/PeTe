import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere

namespace TypicalBH
open Finset
open scoped ComplexConjugate

variable {ι G : Type*} [Fintype ι] [Nontrivial ι]
  [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Lemma 3.8, (3.29). Order the frequencies directly. -/
theorem extremeDifference (e : ι → G) (he : Function.Injective e) :
    ∃ p q : ι, e p - e q ≠ 0 ∧
      ∀ i j, e i - e j = e p - e q → i = p ∧ j = q := by
  obtain ⟨p, _, hp⟩ := exists_max_image univ e univ_nonempty
  obtain ⟨q, _, hq⟩ := exists_min_image univ e univ_nonempty
  have lo (i : ι) := hq i (mem_univ i)
  have hi (i : ι) := hp i (mem_univ i)
  refine ⟨p, q, ?_, ?_⟩
  · intro h
    have eq := sub_eq_zero.mp h
    have allEq (i : ι) : i = q := he (le_antisymm ((hi i).trans eq.le) (lo i))
    obtain ⟨i,j,hij⟩ := exists_pair_ne ι
    exact hij ((allEq i).trans (allEq j).symm)
  · intro i j h
    have h1 := hi i
    have h2 := lo j
    constructor
    · apply he
      exact le_antisymm h1 (by
        by_contra! ht
        exact (ne_of_lt ((sub_lt_sub_right ht (e j)).trans_le (sub_le_sub_left h2 (e p)))) h)
    · apply he
      exact le_antisymm (by
        by_contra! ht
        exact (ne_of_lt ((sub_le_sub_right h1 (e j)).trans_lt (sub_lt_sub_left ht (e p)))) h) h2

/-- The finite coefficient sum in (3.30), simultaneously for every a. -/
theorem extremeCoefficient (e : ι → G) (he : Function.Injective e) :
    ∃ p q : ι, e p - e q ≠ 0 ∧ ∀ a : ι → ℂ,
      (∑ i, ∑ j, if e i - e j = e p - e q then a i * conj (a j) else 0)
        = a p * conj (a q) := by
  classical
  obtain ⟨p,q,h,hu⟩ := extremeDifference e he
  refine ⟨p,q,h,?_⟩
  intro a
  have iffEq (i j : ι) : e i - e j = e p - e q ↔ i = p ∧ j = q := by
    refine ⟨hu i j, ?_⟩
    rintro ⟨rfl,rfl⟩
    rfl
  simp [iffEq, ite_and]

#print axioms extremeDifference
#print axioms extremeCoefficient
end TypicalBH


namespace TypicalBH
open MeasureTheory
open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The estimate on the Fourier coefficient of the nonnegative deficit (3.31). -/
theorem deficitBound (Q : Ω → ℝ) (χ : Ω → ℂ)
    (hQ : ∀ x, 0 ≤ Q x) (hχ : ∀ x, ‖χ x‖ = 1) :
    ‖∫ x, (Q x : ℂ) * χ x ∂μ‖ ≤ ∫ x, Q x ∂μ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, hχ, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hQ _), le_refl]

variable {ι G : Type*} [Fintype ι] [Nontrivial ι]
  [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Reduction of (3.27) to Parseval and the Fourier expansion of the deficit.
The same pair works for every coefficient vector. -/
theorem lowerBound [IsProbabilityMeasure μ] (e : ι → G) (he : Function.Injective e)
    (χ : G → Ω → ℂ) (hχ : ∀ b x, ‖χ b x‖ = 1) :
    ∃ p q : ι, p ≠ q ∧ ∀ (a : ι → ℂ) (P : Ω → ℂ) (M : ℝ),
      (∀ x, ‖P x‖ ^ 2 ≤ M) →
      Integrable (fun x => ‖P x‖ ^ 2) μ →
      (∫ x, ‖P x‖ ^ 2 ∂μ) = ∑ i, ‖a i‖ ^ 2 →
      (∀ b : G, b ≠ 0 →
        (∫ x, ((M - ‖P x‖ ^ 2 : ℝ) : ℂ) * χ b x ∂μ) =
        -(∑ i, ∑ j, if e i - e j = b then a i * conj (a j) else 0)) →
      (∑ i, ‖a i‖ ^ 2) + ‖a p * a q‖ ≤ M := by
  obtain ⟨p,q,h,hc⟩ := extremeCoefficient e he
  refine ⟨p,q,fun hpq => h (sub_eq_zero.mpr (congrArg e hpq)), ?_⟩
  intro a P M hM hi hp hf
  have t := deficitBound (μ := μ) (fun x => M - ‖P x‖ ^ 2)
    (χ (e p - e q)) (fun x => sub_nonneg.mpr (hM x)) (hχ _)
  rw [hf _ h, hc a, norm_neg, norm_mul, RCLike.norm_conj,
      integral_sub (integrable_const M) hi, hp, integral_const] at t
  simp [Measure.real] at t
  rw [norm_mul, add_comm]
  exact le_sub_iff_add_le.mp t

#print axioms deficitBound
#print axioms lowerBound
end TypicalBH

namespace TypicalBH

/-- (3.29) for the actual finite monomial support, ordered lexicographically. -/
theorem monomialDifference {n : ℕ} (Λ : Finset (Fin n → ℕ)) [Nontrivial ↥Λ] :
    let v : ↥Λ → Fin n → ℤ := fun a j => (a.val j : ℤ)
    ∃ p q : ↥Λ, v p - v q ≠ 0 ∧
      ∀ i j, v i - v j = v p - v q → i = p ∧ j = q := by
  intro v
  let e : ↥Λ → Lex (Fin n → ℤ) := fun a => toLex (v a)
  have he : Function.Injective e := by
    intro a b h
    have hv : v a = v b := congrArg ofLex h
    apply Subtype.ext
    funext k
    exact Int.ofNat_injective (congrFun hv k)
  obtain ⟨p,q,h,hu⟩ := extremeDifference e he
  exact ⟨p,q,fun hz => h (congrArg toLex hz),
    fun i j hij => hu i j (congrArg toLex hij)⟩

#print axioms monomialDifference
end TypicalBH

namespace TypicalBH.Torus
open MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
abbrev T (n : ℕ) := Fin n → Circle
variable {n : ℕ}

def whole (n : ℕ) : TopologicalSpace.PositiveCompacts (T n) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
def μ (n : ℕ) := Measure.haarMeasure (whole n)
instance : IsProbabilityMeasure (μ n) := ⟨Measure.haarMeasure_self (K₀ := whole n)⟩
instance : (μ n).IsMulLeftInvariant := by unfold μ; infer_instance

def X (k : Fin n → ℤ) (z : T n) : ℂ := ↑(∏ j, z j ^ k j : Circle)
lemma contX (k : Fin n → ℤ) : Continuous (X k) := by
  unfold X
  change Continuous (fun z : T n => Circle.coeHom (∏ j, z j ^ k j))
  simp only [map_prod]
  apply continuous_finsetProd
  intro j _
  have h : Continuous (fun z : T n => (z j : ℂ)) := continuous_subtype_val.comp (continuous_apply j)
  exact h.zpow₀ (k j) (fun z => Or.inl (Circle.coe_ne_zero (z j)))
lemma normX (k : Fin n → ℤ) (z : T n) : ‖X k z‖ = 1 := Circle.norm_coe _
lemma diffX (k l : Fin n → ℤ) (z : T n) :
    X k z * conj (X l z) = X (k-l) z := by
  simp only [X, Pi.sub_apply, zpow_sub, prod_mul_distrib, prod_inv_distrib,
    Circle.coe_mul, Circle.coe_inv_eq_conj]

lemma orth (k : Fin n → ℤ) (hk : k ≠ 0) : ∫ z, X k z ∂μ n = 0 := by
  obtain ⟨j,hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  let t := Real.pi / (k j : ℝ)
  let y : T n := fun i => if i = j then Circle.exp t else 1
  have pow : Circle.exp t ^ k j = Circle.exp Real.pi := by
    have e : Circle.exp ((k j) • t) = Circle.exp t ^ k j :=
      congrArg Additive.toMul (map_zsmul Circle.expHom (k j) t)
    rw [← e, zsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hj : (k j : ℝ) ≠ 0)]
  have hy : X k y ≠ 1 := by
    unfold X
    rw [prod_eq_single j]
    · simp only [y, if_true, pow]
      exact fun h => Circle.exp_pi_ne_one (Subtype.ext h)
    · intro i _ hi; simp [y,hi]
    · simp
  have h := integral_mul_left_eq_self (μ := μ n) (X k) y
  have hm (z : T n) : X k (y*z) = X k y * X k z := by
    simp only [X, Pi.mul_apply, mul_zpow, prod_mul_distrib, Circle.coe_mul]
  simp only [hm, integral_const_mul] at h
  exact (mul_eq_zero.mp (show (X k y - 1) * (∫ z, X k z ∂μ n) = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hy)

variable {ι : Type*} [Fintype ι]
def P (e : ι → Fin n → ℤ) (a : ι → ℂ) (z : T n) := ∑ i, a i * X (e i) z
lemma contP (e : ι → Fin n → ℤ) (a : ι → ℂ) : Continuous (P e a) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (contX (e i))

lemma expansion (e : ι → Fin n → ℤ) (a : ι → ℂ) (b : Fin n → ℤ) :
    (∫ z, ((‖P e a z‖ ^ 2 : ℝ) : ℂ) * conj (X b z) ∂μ n) =
    ∑ i, ∑ j, if e i - e j = b then a i * conj (a j) else 0 := by
  let f := fun i j (z : T n) => (a i * conj (a j)) * X (e i - e j - b) z
  have cf (i j : ι) : Continuous (f i j) := continuous_const.mul (contX _)
  have ex (z : T n) : ((‖P e a z‖ ^ 2 : ℝ) : ℂ) * conj (X b z) =
      ∑ i, ∑ j, f i j z := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [P, map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold f
    rw [← diffX, ← diffX]
    ring
  simp_rw [ex]
  rw [integral_finsetSum _ (fun i _ =>
    (continuous_finsetSum _ (fun j _ => cf i j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ =>
    (cf i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply sum_congr rfl
  intro j _
  unfold f
  rw [integral_const_mul]
  split_ifs with h
  · simp [h, X, Measure.real]
  · rw [orth _ (sub_ne_zero.mpr h), mul_zero]

lemma parseval (e : ι → Fin n → ℤ) (he : Function.Injective e) (a : ι → ℂ) :
    (∫ z, ‖P e a z‖ ^ 2 ∂μ n) = ∑ i, ‖a i‖ ^ 2 := by
  classical
  have h := expansion e a 0
  have h0 (z : T n) : X 0 z = 1 := by simp [X]
  simp only [h0, map_one, mul_one, integral_complex_ofReal, sub_eq_zero,
    he.eq_iff] at h
  apply Complex.ofReal_injective
  simpa [Complex.mul_conj, Complex.sq_norm] using h

lemma deficit (e : ι → Fin n → ℤ) (a : ι → ℂ) (M : ℝ)
    (b : Fin n → ℤ) (hb : b ≠ 0) :
    (∫ z, ((M - ‖P e a z‖ ^ 2 : ℝ) : ℂ) * conj (X b z) ∂μ n) =
    -(∑ i, ∑ j, if e i - e j = b then a i * conj (a j) else 0) := by
  have c : Continuous (fun z => conj (X b z)) := (contX b).star
  simp only [Complex.ofReal_sub, sub_mul]
  rw [integral_sub, expansion, integral_const_mul, integral_conj, orth _ hb,
    map_zero, mul_zero, zero_sub]
  · exact (continuous_const.mul c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((Complex.continuous_ofReal.comp ((contP e a).norm.pow 2)).mul c
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Lemma 3.8 for all finite sets of distinct integer frequencies. -/
theorem extremeBound [Nontrivial ι] (e : ι → Fin n → ℤ) (he : Function.Injective e) :
    ∃ p q : ι, p ≠ q ∧ ∀ (a : ι → ℂ) (M : ℝ),
      (∀ z, ‖P e a z‖ ^ 2 ≤ M) → (∑ i, ‖a i‖ ^ 2) + ‖a p * a q‖ ≤ M := by
  obtain ⟨p,q,hpq,h⟩ := lowerBound (μ := μ n)
    (fun i => toLex (e i)) (toLex.injective.comp he)
    (fun b z => conj (X (ofLex b) z)) (by intros; simp [normX])
  refine ⟨p,q,hpq,?_⟩
  intro a M hM
  apply h a (P e a) M hM
  · exact ((contP e a).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact parseval e he a
  · intro b hb
    rw [deficit e a M (ofLex b) (fun hz => hb (congrArg toLex hz))]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h0 : e i - e j = ofLex b
    · rw [if_pos h0, if_pos (show toLex (e i) - toLex (e j) = b from congrArg toLex h0)]
    · rw [if_neg h0, if_neg (show toLex (e i) - toLex (e j) ≠ b from fun h1 => h0 (congrArg ofLex h1))]

def poly (Λ : Finset (Fin n → ℕ)) (a : ↥Λ → ℂ) (z : T n) : ℂ :=
  ∑ i : ↥Λ, a i * ∏ j, (z j : ℂ) ^ i.val j

/-- Equation (3.27), with the supremum taken on the distinguished boundary. -/
theorem lemma38 (Λ : Finset (Fin n → ℕ)) [Nontrivial ↥Λ] :
    ∃ p q : ↥Λ, p ≠ q ∧ ∀ a : ↥Λ → ℂ,
      (∑ i, ‖a i‖ ^ 2) + ‖a p * a q‖ ≤ (⨆ z : T n, ‖poly Λ a z‖) ^ 2 := by
  let e : ↥Λ → Fin n → ℤ := fun i j => i.val j
  have he : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    funext k
    exact Int.ofNat_injective (congrFun hij k)
  obtain ⟨p,q,hpq,h⟩ := extremeBound e he
  refine ⟨p,q,hpq,?_⟩
  intro a
  have hp : poly Λ a = P e a := by
    funext z
    unfold poly P
    apply sum_congr rfl
    intro i _
    congr 1
    change _ = Circle.coeHom (∏ j, z j ^ (e i j))
    rw [map_prod]
    apply prod_congr rfl
    intro j _
    simp only [e, zpow_natCast, map_pow]
    rfl
  rw [hp]
  apply h a
  intro z
  exact pow_le_pow_left₀ (norm_nonneg _) (le_ciSup
    (isCompact_range (contP e a).norm).bddAbove z) 2

#print axioms orth
#print axioms expansion
#print axioms parseval
#print axioms deficit
#print axioms extremeBound
#print axioms lemma38
end
end TypicalBH.Torus

namespace TypicalBH.Torus
open Finset
noncomputable section
abbrev Disc := Metric.closedBall (0 : ℂ) 1
variable {n : ℕ}
def discPoly (Λ : Finset (Fin n → ℕ)) (a : ↥Λ → ℂ) (z : Fin n → Disc) : ℂ :=
  ∑ i : ↥Λ, a i * ∏ j, (z j : ℂ) ^ i.val j

theorem lemma38Polydisc (Λ : Finset (Fin n → ℕ)) [Nontrivial ↥Λ] :
    ∃ p q : ↥Λ, p ≠ q ∧ ∀ a : ↥Λ → ℂ,
      (∑ i, ‖a i‖ ^ 2) + ‖a p * a q‖ ≤
        (⨆ z : Fin n → Disc, ‖discPoly Λ a z‖) ^ 2 := by
  obtain ⟨p,q,hpq,h⟩ := lemma38 Λ
  refine ⟨p,q,hpq,?_⟩
  intro a
  have c : Continuous (discPoly Λ a) := by
    unfold discPoly
    fun_prop
  let _ : CompactSpace Disc := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have bd := (isCompact_range c.norm).bddAbove
  let inc : T n → Fin n → Disc := fun z j => ⟨z j, by rw [Metric.mem_closedBall, dist_zero_right]; exact (Circle.norm_coe _).le⟩
  have ct : Continuous (poly Λ a) := by
    unfold poly
    fun_prop
  have nn : 0 ≤ ⨆ z : T n, ‖poly Λ a z‖ :=
    (norm_nonneg _).trans (le_ciSup (isCompact_range ct.norm).bddAbove (1 : T n))
  exact (h a).trans (pow_le_pow_left₀ nn (ciSup_le fun z => le_ciSup bd (inc z)) 2)

#print axioms lemma38Polydisc
end
end TypicalBH.Torus

open Finset

namespace TypicalBH

/-- Lemma 3.1, the coefficient estimate in (3.1) for arbitrary finite supports. -/
theorem coefficientBound {ι : Type*} [Fintype ι] {m : ℕ} (hm : 0 < m) (a : ι → ℂ) :
    (∑ i, ‖a i‖ ^ (2 * (m : ℝ) / (m + 1))) ^ (((m : ℝ) + 1) / (2 * m)) ≤
      (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * Real.sqrt (∑ i, ‖a i‖ ^ 2) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let p : ℝ := (m + 1 : ℝ) / m
  let q : ℝ := 2 * (m : ℝ) / (m + 1)
  have hp : 1 ≤ p := (one_le_div hm').mpr (by linarith)
  have hqp : q * p = 2 := by unfold q p; field_simp
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ
    (f := fun i => ‖a i‖ ^ q) hp (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  simp only [← Real.rpow_mul (norm_nonneg _), hqp, Real.rpow_two, card_univ] at h
  have t := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (show 0 ≤ ∑ i, ‖a i‖ ^ q from sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)), ← Real.rpow_mul (Nat.cast_nonneg (Fintype.card ι)),
    show p * (1 / 2) = ((m : ℝ) + 1) / (2 * m) by unfold p; ring,
    show (p - 1) * (1 / 2) = 1 / (2 * (m : ℝ)) by unfold p; field_simp; ring] at t
  exact t

#print axioms coefficientBound
end TypicalBH

namespace TypicalBH.Torus
open Finset MeasureTheory
noncomputable section
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
variable {n : ℕ}
def supDisc (Λ : Finset (Fin n → ℕ)) (a : ↥Λ → ℂ) : ℝ :=
  ⨆ z : Fin n → Disc, ‖discPoly Λ a z‖

/-- The second half of (3.1) on the entire closed polydisc. -/
theorem parsevalDisc (Λ : Finset (Fin n → ℕ)) (a : ↥Λ → ℂ) :
    (∫ z, ‖poly Λ a z‖ ^ 2 ∂μ n) = ∑ i, ‖a i‖ ^ 2 ∧
      Real.sqrt (∑ i, ‖a i‖ ^ 2) ≤ supDisc Λ a := by
  let e : ↥Λ → Fin n → ℤ := fun i j => i.val j
  have he : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    funext k
    exact Int.ofNat_injective (congrFun hij k)
  have hp : poly Λ a = P e a := by
    funext z
    unfold poly P
    apply sum_congr rfl
    intro i _
    congr 1
    change _ = Circle.coeHom (∏ j, z j ^ (e i j))
    rw [map_prod]
    apply prod_congr rfl
    intro j _
    simp only [e, zpow_natCast, map_pow]
    rfl
  have hpv : (∫ z, ‖poly Λ a z‖ ^ 2 ∂μ n) = ∑ i, ‖a i‖ ^ 2 := by
    rw [hp, parseval e he a]
  refine ⟨hpv, ?_⟩
  have c : Continuous (discPoly Λ a) := by unfold discPoly; fun_prop
  let _ : CompactSpace Disc := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have bd := (isCompact_range c.norm).bddAbove
  let inc : T n → Fin n → Disc := fun z j => ⟨z j, by rw [Metric.mem_closedBall, dist_zero_right]; exact (Circle.norm_coe _).le⟩
  have le (z : T n) : ‖poly Λ a z‖ ≤ supDisc Λ a := le_ciSup bd (inc z)
  have nn := (norm_nonneg _).trans (le 1)
  rw [← hpv, Real.sqrt_le_iff]
  refine ⟨nn, ?_⟩
  have ct : Continuous (poly Λ a) := hp.symm ▸ contP e a
  have hi := integral_mono (μ := μ n)
    ((ct.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const ((supDisc Λ a) ^ 2)) (fun z => pow_le_pow_left₀ (norm_nonneg _) (le z) 2)
  simpa [Measure.real] using hi

/-- Lemma 3.1, equation (3.2). Real division also gives the stipulated ratio at zero. -/
theorem ratioBound {m : ℕ} (hm : 0 < m) (Λ : Finset (Fin n → ℕ)) (a : ↥Λ → ℂ) :
    (∑ i, ‖a i‖ ^ (2 * (m : ℝ) / (m + 1))) ^ (((m : ℝ) + 1) / (2 * m)) /
      supDisc Λ a ≤ (Λ.card : ℝ) ^ (1 / (2 * (m : ℝ))) := by
  have hb := coefficientBound hm a
  rw [Fintype.card_coe] at hb
  have h := (parsevalDisc Λ a).2
  rcases (Real.sqrt_nonneg _ |>.trans h).eq_or_lt with hz | hp
  · rw [← hz, div_zero]; positivity
  · exact (div_le_iff₀ hp).mpr (hb.trans (mul_le_mul_of_nonneg_left h (by positivity)))

#print axioms parsevalDisc
#print axioms ratioBound
end
end TypicalBH.Torus

open MeasureTheory ProbabilityTheory
namespace TypicalBH
/-- Equation (4.1). -/
theorem radialCut {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Ω → ℝ} {A : Set Ω} {N : ℝ}
    (hN : 0 < N) (hs : ∀ x, 0 ≤ S x) (hi : Integrable S μ)
    (hm : (∫ x, S x ∂μ) ≤ N) (hind : IndepSet A {x | S x ≤ 2*N} μ) :
    μ.real A ≤ 2 * μ.real (A ∩ {x | S x ≤ 2*N}) := by
  have h := (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall hs) hi (2*N)).trans hm
  have ht : μ.real {x | 2*N ≤ S x} ≤ 1/2 :=
    le_of_mul_le_mul_left (h.trans_eq (by ring)) (by positivity : 0 < 2*N)
  have hu : {x | S x ≤ 2*N} ∪ {x | 2*N ≤ S x} = Set.univ :=
    Set.eq_univ_of_forall fun x => le_total (S x) (2*N)
  have hu' := measureReal_union_le (μ := μ) {x | S x ≤ 2*N} {x | 2*N ≤ S x}
  rw [hu, probReal_univ] at hu'
  have hl : 1/2 ≤ μ.real {x | S x ≤ 2*N} := by linarith
  have he : μ.real (A ∩ {x | S x ≤ 2*N}) = μ.real A * μ.real {x | S x ≤ 2*N} := by
    simp only [Measure.real, hind.measure_inter_eq_mul, ENNReal.toReal_mul]
  rw [he]
  linarith [mul_le_mul_of_nonneg_left hl (measureReal_nonneg (μ := μ) (s := A))]
#print axioms radialCut
end TypicalBH

namespace TypicalBH.Torus
noncomputable section
variable {n : ℕ} {Λ : Finset (Fin n → ℕ)}
def energy (a : ↥Λ → ℂ) := ∑ i, ‖a i‖ ^ 2
def ratio (m : ℕ) (a : ↥Λ → ℂ) :=
  (∑ i, ‖a i‖ ^ (2 * (m : ℝ) / (m + 1))) ^ (((m : ℝ) + 1) / (2 * m)) / supDisc Λ a

/-- (4.2) in squared form. -/
theorem twoCoordinates [Nontrivial ↥Λ] {m : ℕ} (hm : 0 < m) :
    let N := (Fintype.card ↥Λ : ℝ)
    let D := N ^ (1 / (m : ℝ))
    ∃ p q : ↥Λ, p ≠ q ∧ ∀ a : ↥Λ → ℂ,
      1 < ratio m a → energy a ≤ 2*N →
      ‖a p * a q‖ ≤ 2*N*(D-1) ∧ supDisc Λ a ^ 2 ≤ 2*N*D := by
  intro N D
  obtain ⟨p,q,hpq,h⟩ := lemma38Polydisc Λ
  refine ⟨p,q,hpq,?_⟩
  intro a ha hr
  have hn : 1 ≤ N := by
    unfold N
    exact_mod_cast (show 1 ≤ Fintype.card ↥Λ from Fintype.card_pos)
  have hd : 1 ≤ D := Real.one_le_rpow hn (by positivity)
  have hs : 0 ≤ energy a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb := (Real.sqrt_nonneg _).trans (parsevalDisc Λ a).2
  unfold ratio at ha
  have hp : 0 < supDisc Λ a := hb.lt_of_ne fun he => by
    rw [← he, div_zero] at ha
    norm_num at ha
  rw [lt_div_iff₀ hp, one_mul] at ha
  have hu : supDisc Λ a ≤ N ^ (1 / (2 * (m : ℝ))) * Real.sqrt (energy a) :=
    ha.le.trans (coefficientBound hm a)
  have hu2 := pow_le_pow_left₀ hb hu 2
  rw [mul_pow, Real.sq_sqrt hs, ← Real.rpow_mul_natCast (by linarith : 0 ≤ N),
    show (1 / (2 * (m : ℝ))) * (↑(2:ℕ) : ℝ) = 1 / (m : ℝ) by push_cast; ring] at hu2
  change supDisc Λ a ^ 2 ≤ D * energy a at hu2
  have hl : energy a + ‖a p * a q‖ ≤ supDisc Λ a ^ 2 := h a
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hd)]
  · nlinarith [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ D)]
#print axioms twoCoordinates
end
end TypicalBH.Torus


namespace TypicalBH.Small
open MeasureTheory Set Real
noncomputable section

def K (x u : ℝ) := exp (-u) * (1 - exp (-(x^2 / u)))

lemma bound {u : ℝ} (hu : 0 < u) (x : ℝ) :
    0 ≤ K x u ∧ K x u ≤ exp (-u) ∧ K x u ≤ exp (-u) * (x^2 / u) := by
  have hp := (exp_pos (-u)).le
  have h : 0 ≤ x^2 / u := by positivity
  unfold K
  refine ⟨mul_nonneg hp (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr h))), ?_, ?_⟩
  · exact mul_le_of_le_one_right hp (sub_le_self _ (exp_pos _).le)
  · exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(x^2 / u))]) hp

lemma integrableK (x : ℝ) : IntegrableOn (K x) (Ioi 0) := by
  apply Integrable.mono' (integrableOn_exp_neg_Ioi 0)
  · unfold K
    exact (by fun_prop : Measurable (fun u : ℝ => exp (-u) * (1 - exp (-(x^2/u))))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (bound hu x).1]
    exact (bound hu x).2.1

lemma splitAt {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : IntegrableOn f (Ioi a)) :
    (∫ u in Ioi a, f u) = (∫ u in Ioc a b, f u) + ∫ u in Ioi b, f u := by
  rw [← setIntegral_union (show Disjoint (Ioc a b) (Ioi b) from
    Set.disjoint_left.mpr fun _ h k => not_lt_of_ge h.2 k) measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hab)), Ioc_union_Ioi_eq_Ioi hab]

/-- The integral estimate in (3.33), including all three intervals (3.34)–(3.36). -/
theorem integral_bound {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (∫ u in Ioi (0 : ℝ), K x u) ≤ 2 * x^2 * log (exp 1 / x) := by
  have h : 0 < x^2 := by positivity
  have h1 : x^2 ≤ 1 := by nlinarith
  have hi := integrableK x
  have hj := hi.mono_set (Ioi_subset_Ioi h.le)
  have hA : (∫ u in Ioc 0 (x^2), K x u) ≤ x^2 := by
    calc
      _ ≤ ∫ _u in Ioc (0 : ℝ) (x^2), (1 : ℝ) := by
        apply setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) (integrable_const (1 : ℝ)) measurableSet_Ioc
        intro u hu
        exact (bound hu.1 x).2.1.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hu.1.le))
      _ = _ := by simp [volume_real_Ioc, h.le]
  have hB : (∫ u in Ioc (x^2) 1, K x u) ≤ x^2 * log (1 / x^2) := by
    have hc : ContinuousOn (fun u : ℝ => x^2 * (1 / u)) (Icc (x^2) 1) :=
      continuousOn_const.mul (continuousOn_const.div continuousOn_id fun u hu =>
        (h.trans_le hu.1).ne')
    calc
      _ ≤ ∫ u in Ioc (x^2) 1, x^2 * (1 / u) := by
        apply setIntegral_mono_on (hj.mono_set Ioc_subset_Ioi_self)
          (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
        intro u hu
        have hu0 := h.trans hu.1
        rw [← mul_div_assoc, mul_one]
        exact (bound hu0 x).2.2.trans (mul_le_of_le_one_left (by positivity)
          (exp_le_one_iff.mpr (neg_nonpos.mpr hu0.le)))
      _ = _ := by rw [integral_const_mul, ← intervalIntegral.integral_of_le h1,
        integral_one_div_of_pos h zero_lt_one]
  have hC : (∫ u in Ioi (1 : ℝ), K x u) ≤ x^2 := by
    calc
      _ ≤ ∫ u in Ioi (1 : ℝ), x^2 * exp (-u) := by
        apply setIntegral_mono_on (hj.mono_set (Ioi_subset_Ioi h1))
          ((integrableOn_exp_neg_Ioi 1).const_mul _) measurableSet_Ioi
        intro u hu
        rw [mul_comm (x^2)]
        exact (bound (zero_lt_one.trans hu) x).2.2.trans
          (mul_le_mul_of_nonneg_left (div_le_self h.le (le_of_lt hu)) (exp_pos _).le)
      _ ≤ _ := by
        rw [integral_const_mul, integral_exp_neg_Ioi]
        exact mul_le_of_le_one_right h.le (exp_le_one_iff.mpr (by norm_num))
  rw [splitAt h.le hi, splitAt h1 hj]
  refine (add_le_add hA (add_le_add hB hC)).trans_eq ?_
  rw [log_div (exp_pos 1).ne' hx.ne', log_exp, log_div one_ne_zero h.ne', log_one, log_pow]
  push_cast
  ring

#print axioms integral_bound

open ProbabilityTheory

/-- A real law with the unit exponential density on the positive half-line. -/
def UnitExp (ν : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Measurable f →
    (∫ u, f u ∂ν) = ∫ u in Ioi (0 : ℝ), exp (-u) * f u

lemma cdf {ν : Measure ℝ} (hv : UnitExp ν) {t : ℝ} (ht : 0 ≤ t) :
    (∫ v, (Iic t).indicator (fun _ => (1 : ℝ)) v ∂ν) = 1 - exp (-t) := by
  rw [hv _ (measurable_const.indicator measurableSet_Iic)]
  have he (v : ℝ) : exp (-v) * (Iic t).indicator (fun _ => (1 : ℝ)) v =
      (Iic t).indicator (fun u => exp (-u)) v := by
    by_cases h : v ∈ Iic t <;> simp [h]
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  have hs := splitAt ht (integrableOn_exp_neg_Ioi 0)
  rw [integral_exp_neg_Ioi_zero, integral_exp_neg_Ioi] at hs
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem product_bound {U V : Ω → ℝ} (hu : Measurable U) (hv : Measurable V)
    (hind : IndepFun U V μ) (hU : UnitExp (μ.map U)) (hV : UnitExp (μ.map V))
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    μ.real {ω | U ω * V ω ≤ x^2} ≤ 2 * x^2 * log (exp 1 / x) := by
  let s := {p : ℝ × ℝ | p.1 * p.2 ≤ x^2}
  have hs : MeasurableSet s := measurableSet_le (measurable_fst.mul measurable_snd) measurable_const
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable).mp hind
  have hp : μ.real {ω | U ω * V ω ≤ x^2} = ((μ.map U).prod (μ.map V)).real s := by
    rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply (hu.prodMk hv) hs]
    rfl
  let f := s.indicator (fun _ => (1 : ℝ))
  have hm : Measurable f := measurable_const.indicator hs
  have hi : Integrable f ((μ.map U).prod (μ.map V)) := (integrable_const _).indicator hs
  rw [hp, ← integral_indicator_one hs]
  change (∫ p, f p ∂(μ.map U).prod (μ.map V)) ≤ _
  rw [integral_prod _ hi, hU _ hm.stronglyMeasurable.integral_prod_right'.measurable]
  refine le_trans (le_of_eq ?_) (integral_bound hx hx1)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu0
  have hpos : 0 < u := hu0
  have he (v : ℝ) : f (u,v) = (Iic (x^2 / u)).indicator (fun _ => (1 : ℝ)) v := by
    simp only [f, s, Set.indicator, mem_ofPred_eq, Set.mem_Iic, le_div_iff₀ hpos, mul_comm v u]
  simp_rw [he]
  rw [cdf hV (by positivity)]
  rfl

theorem lemma310 {g₁ g₂ : Ω → ℂ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hind : IndepFun g₁ g₂ μ)
    (h₁ : UnitExp (μ.map (fun ω => ‖g₁ ω‖^2)))
    (h₂ : UnitExp (μ.map (fun ω => ‖g₂ ω‖^2)))
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    μ.real {ω | ‖g₁ ω * g₂ ω‖ ≤ x} ≤ 2 * x^2 * log (exp 1 / x) := by
  have hm : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
  have he : {ω | ‖g₁ ω * g₂ ω‖ ≤ x} = {ω | ‖g₁ ω‖^2 * ‖g₂ ω‖^2 ≤ x^2} := by
    ext ω
    simp only [mem_ofPred_eq, ← mul_pow, ← norm_mul, sq_le_sq₀ (norm_nonneg _) hx.le]
  rw [he]
  exact product_bound (hm.comp hg₁) (hm.comp hg₂) (hind.comp hm hm) h₁ h₂ hx hx1

#print axioms lemma310
end
end TypicalBH.Small


open Filter MeasureTheory
namespace TypicalBH

set_option maxHeartbeats 500000 in
private lemma logStep {x : ℝ} (hx : 1 ≤ x) :
    Real.log x / x^2 ≤
      2 * (Real.log x + 1) / x - 2 * (Real.log (x+1) + 1) / (x+1) := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos h1 h0)
  rw [Real.log_div h1.ne' h0.ne'] at h
  have hl : Real.log (x+1) ≤ Real.log x + 1 / x := by
    rw [add_div, div_self h0.ne'] at h
    linarith
  calc
    _ ≤ 2 * Real.log x / (x * (x+1)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos h0) (mul_pos h0 h1)]
      linarith only [mul_nonneg (mul_nonneg h0.le (sub_nonneg.mpr hx)) (Real.log_nonneg hx)]
    _ = 2 * (Real.log x + 1) / x - 2 * (Real.log x + 1/x + 1) / (x+1) := by
      field_simp
      ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_left hl 1) (show (0 : ℝ) ≤ 2 by norm_num)) h1.le) _

theorem summableLogDivSq : Summable (fun m : ℕ => Real.log m / (m : ℝ)^2) := by
  rw [← summable_nat_add_iff 1]
  let F : ℕ → ℝ := fun n => 2 * (Real.log (n+1 : ℝ) + 1) / (n+1 : ℝ)
  have hlog (n : ℕ) : 0 ≤ Real.log (n+1 : ℝ) := Real.log_nonneg (by simp)
  refine summable_of_sum_range_le (c := F 0) ?_ ?_
  · intro n
    push_cast
    exact div_nonneg (hlog n) (sq_nonneg _)
  · intro n
    refine le_trans ?_ (show F 0 - F n ≤ F 0 from sub_le_self _ ?_)
    · rw [← Finset.sum_range_sub']
      apply Finset.sum_le_sum
      intro i _
      simp only [F, Nat.cast_add, Nat.cast_one]
      exact logStep (by simp)
    · unfold F
      have := hlog n
      positivity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem aeEventuallyAvoid (s : ℕ → Set Ω) (C : ℝ)
    (h : ∀ m : ℕ, 2 ≤ m → (μ (s m)).toReal ≤ C * (Real.log m / (m : ℝ)^2)) :
    ∀ᵐ x ∂μ, ∀ᶠ m in atTop, x ∉ s m := by
  have hs : Summable (fun m => (μ (s m)).toReal) := by
    rw [← summable_nat_add_iff 2]
    exact Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
      (fun m => h (m+2) (by omega))
      ((summable_nat_add_iff 2).mpr (summableLogDivSq.mul_left C))
  have eq := ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hs
  simp only [ENNReal.ofReal_toReal (measure_ne_top _ _)] at eq
  apply ae_eventually_notMem
  rw [← eq]
  exact ENNReal.ofReal_ne_top

/-- Theorem A, (1.1) implies (1.2); no independence assumption is needed. -/
theorem eventuallyContractive (R : ℕ → Ω → ℝ) (C : ℝ)
    (h : ∀ m : ℕ, 2 ≤ m →
      (μ {x | 1 < R m x}).toReal ≤ C * Real.log m / (m : ℝ)^2) :
    μ {x | ∀ᶠ m in atTop, R m x ≤ 1} = 1 := by
  have ha := aeEventuallyAvoid (μ := μ) (fun m => {x | 1 < R m x}) C
    (fun m hm => by rw [← mul_div_assoc]; exact h m hm)
  have ht : ∀ᵐ x ∂μ, ∀ᶠ m in atTop, R m x ≤ 1 := by
    simpa only [Set.mem_ofPred_eq, not_lt] using ha
  rw [← measure_univ (μ := μ)]
  apply measure_congr
  filter_upwards [ht] with x hx
  exact propext ⟨fun _ => Set.mem_univ x, fun _ => hx⟩

#print axioms summableLogDivSq
#print axioms aeEventuallyAvoid
#print axioms eventuallyContractive
end TypicalBH

namespace TypicalBH.Torus
open MeasureTheory ProbabilityTheory
/-- Bound before exploiting the remaining coordinates. Useful for bounded supports. -/
theorem boundedSupport {n m : ℕ} {Λ : Finset (Fin n → ℕ)} [Nontrivial ↥Λ]
    (hm : 0 < m) {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (g : Ω → ↥Λ → ℂ)
    (hg : ∀ i, Measurable (fun w => g w i))
    (hi : ∀ i j, i ≠ j → IndepFun (fun w => g w i) (fun w => g w j) ν)
    (he : ∀ i, Small.UnitExp (ν.map (fun w => ‖g w i‖ ^ 2))) :
    let N := (Fintype.card ↥Λ : ℝ)
    let x := 2*N*(N ^ (1 / (m : ℝ)) - 1)
    let A := {w | 1 < ratio m (g w)}
    let S := fun w => energy (g w)
    Integrable S ν → (∫ w, S w ∂ν) ≤ N →
    IndepSet A {w | S w ≤ 2*N} ν → 0 < x → x ≤ 1 →
    ν.real A ≤ 4 * x^2 * Real.log (Real.exp 1 / x) := by
  intro N x A S hint hmean hind hx hx1
  obtain ⟨p,q,hpq,h⟩ := twoCoordinates (Λ := Λ) hm
  have hn : 0 < N := by unfold N; positivity
  have hs : ∀ w, 0 ≤ S w := fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have cut := radialCut hn hs hint hmean hind
  have sub : A ∩ {w | S w ≤ 2*N} ⊆ {w | ‖g w p * g w q‖ ≤ x} :=
    fun w hw => (h (g w) hw.1 hw.2).1
  have bound := (measureReal_mono (μ := ν) sub).trans
    (Small.lemma310 (hg p) (hg q) (hi p q hpq) (he p) (he q) hx hx1)
  linarith
#print axioms boundedSupport
end TypicalBH.Torus

namespace TypicalBH.Small
open MeasureTheory Real Set ProbabilityTheory
noncomputable section

/-- The standard complex Gaussian density, normalized for E|g|² = 1. -/
def complexGaussian : Measure ℂ :=
  volume.withDensity (fun z : ℂ => ENNReal.ofReal (exp (-(‖z‖ ^ 2)) / π))

theorem gaussian_radial (f : ℝ → ℝ) :
    (∫ z, f (‖z‖ ^ 2) ∂complexGaussian) =
      ∫ u in Ioi (0 : ℝ), exp (-u) * f u := by
  unfold complexGaussian
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ exp (-(‖_‖ ^ 2)) / π), smul_eq_mul]
  calc
    _ = ∫ x in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          x.1 * (exp (-(x.1 ^ 2)) / π * f (x.1 ^ 2)) := by
      rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
      simp_rw [Complex.norm_polarCoord_symm, smul_eq_mul, sq_abs]
    _ = (∫ r in Ioi (0 : ℝ), r * (exp (-(r ^ 2)) / π * f (r ^ 2))) *
          ∫ _ in Ioo (-π) π, (1 : ℝ) := by
      rw [← setIntegral_prod_mul, Measure.volume_eq_prod]
      simp_rw [mul_one]
    _ = _ := by
      rw [setIntegral_const, volume_real_Ioo_of_le (by linarith [pi_pos]), smul_eq_mul,
        mul_one, ← integral_mul_const]
      conv_rhs => rw [← integral_comp_rpow_Ioi_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro u _
      simp only [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, rpow_two]
      field_simp [pi_ne_zero]
      ring

instance gaussianProbability : IsProbabilityMeasure complexGaussian := by
  have h := gaussian_radial (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, integral_exp_neg_Ioi_zero,
    measureReal_def] at h
  constructor
  have hne : complexGaussian univ ≠ ⊤ := by
    intro ht
    simp [ht] at h
  simpa [ENNReal.ofReal_toReal hne] using congrArg ENNReal.ofReal h

theorem gaussian_unitExp :
    UnitExp (complexGaussian.map (fun z : ℂ => ‖z‖ ^ 2)) := by
  intro f hf
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]
  exact gaussian_radial f

theorem gaussian_squared_modulus {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℂ} (hg : Measurable g) (hlaw : μ.map g = complexGaussian) :
    UnitExp (μ.map (fun ω => ‖g ω‖ ^ 2)) := by
  have h := gaussian_unitExp
  rw [← hlaw, Measure.map_map (by fun_prop) hg] at h
  exact h

theorem lemma310_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g₁ g₂ : Ω → ℂ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hind : IndepFun g₁ g₂ μ)
    (h₁ : μ.map g₁ = complexGaussian) (h₂ : μ.map g₂ = complexGaussian)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    μ.real {ω | ‖g₁ ω * g₂ ω‖ ≤ x} ≤ 2 * x^2 * log (exp 1 / x) :=
  lemma310 hg₁ hg₂ hind (gaussian_squared_modulus hg₁ h₁)
    (gaussian_squared_modulus hg₂ h₂) hx hx1

#print axioms gaussianProbability
#print axioms gaussian_radial
#print axioms gaussian_unitExp
#print axioms lemma310_gaussian
end
end TypicalBH.Small

namespace TypicalBH
open MeasureTheory ProbabilityTheory Real Finset
variable {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
lemma expMoment {U : Ω → ℝ} (hu : Measurable U) (he : Small.UnitExp (ν.map U))
    {v : ℝ} (hv : v < 1) : (∫ w, exp (v * U w) ∂ν) = 1 / (1-v) := by
  have hm : Measurable (fun x : ℝ => exp (v*x)) := by fun_prop
  rw [← integral_map hu.aemeasurable hm.aestronglyMeasurable, he _ hm]
  simp_rw [← Real.exp_add, show ∀ x : ℝ, -x + v*x = (v-1)*x by intro x; ring]
  rw [integral_exp_mul_Ioi (sub_neg.mpr hv), mul_zero, exp_zero]
  rw [← neg_sub 1 v, neg_div_neg_eq]

lemma indepProdMoment (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i))
    (hi : iIndepFun f ν) (s : Finset ι) :
    (∫ w, ∏ i ∈ s, f i w ∂ν) = ∏ i ∈ s, ∫ w, f i w ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.real]
  | @insert i s h ih =>
    have hm := s.measurable_prod (f := f) fun j _ => hf j
    have ht := (hi.indepFun_finsetProd_of_notMem hf h).symm
    have hfun : (∏ j ∈ s, f j) = (fun w => ∏ j ∈ s, f j w) := by
      ext w; simp
    rw [hfun] at ht
    simp only [prod_insert h]
    rw [← ih]
    exact ht.integral_fun_mul_eq_mul_integral (hf i).aestronglyMeasurable hm.aestronglyMeasurable

theorem sumExpMoment [Fintype ι] (U : ι → Ω → ℝ)
    (hu : ∀ i, Measurable (U i)) (he : ∀ i, Small.UnitExp (ν.map (U i)))
    (hi : iIndepFun U ν) {v : ℝ} (hv : v < 1) :
    (∫ w, exp (v * ∑ i, U i w) ∂ν) = (1/(1-v)) ^ Fintype.card ι := by
  let f := fun i w => exp (v * U i w)
  have hf (i : ι) : Measurable (f i) := (measurable_const.mul (hu i)).exp
  have hind : iIndepFun f ν := hi.comp (fun _ x => exp (v*x)) (by intro; fun_prop)
  simp only [Finset.mul_sum, Real.exp_sum]
  rw [indepProdMoment f hf hind]
  simp only [f, expMoment (ν := ν) (hu _) (he _) hv, prod_const, card_univ]

/-- Chernoff estimate (3.6) for independent unit exponential variables. -/
theorem energyTail [Fintype ι] (U : ι → Ω → ℝ)
    (hu : ∀ i, Measurable (U i)) (he : ∀ i, Small.UnitExp (ν.map (U i)))
    (hi : iIndepFun U ν) {c : ℝ} (hc : 1 < c) :
    let N := (Fintype.card ι : ℝ)
    ν.real {w | c*N < ∑ i, U i w} ≤ exp (-N * (c-1-log c)) := by
  intro N
  have cp : 0 < c := by linarith
  let v := 1 - 1/c
  have vp : 0 < v := sub_pos.mpr ((div_lt_one cp).mpr hc)
  have vl : v < 1 := sub_lt_self _ (by positivity)
  have hm := sumExpMoment U hu he hi vl
  have hcv : 1/(1-v) = c := by unfold v; rw [sub_sub_cancel, one_div_one_div]
  rw [hcv] at hm
  let Y := fun w => exp (v * ∑ i, U i w)
  have hint : Integrable Y ν := by
    by_contra h
    exact (ne_of_gt (pow_pos cp (Fintype.card ι))) ((integral_undef h).symm.trans hm).symm
  have bound := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun w => (exp_pos _).le)) hint (exp (v*(c*N)))
  rw [hm] at bound
  have sub : {w | c*N < ∑ i, U i w} ⊆ {w | exp (v*(c*N)) ≤ Y w} :=
    fun w hw => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hw) vp.le)
  apply (measureReal_mono (μ := ν) sub).trans
  apply le_of_mul_le_mul_left _ (exp_pos (v*(c*N)))
  apply bound.trans
  rw [← Real.exp_add, show v*(c*N) + -N*(c-1-log c) = N*log c by
    unfold v; field_simp; ring]
  unfold N
  rw [Real.exp_nat_mul, Real.exp_log cp]

theorem lemma33a [Fintype ι] (g : ι → Ω → ℂ)
    (hg : ∀ i, Measurable (g i)) (hi : iIndepFun g ν)
    (he : ∀ i, Small.UnitExp (ν.map (fun w => ‖g i w‖^2))) {c : ℝ} (hc : 1 < c) :
    let N := (Fintype.card ι : ℝ)
    ν.real {w | c*N < ∑ i, ‖g i w‖ ^ 2} ≤ exp (-N * (c-1-log c)) :=
  energyTail (fun i w => ‖g i w‖^2) (fun i => (hg i).norm.pow_const 2) he
    (hi.comp (fun _ z => ‖z‖ ^ 2) (by intro; fun_prop)) hc
#print axioms sumExpMoment
#print axioms lemma33a
end TypicalBH

namespace TypicalBH.Torus
open MeasureTheory
variable {n m : ℕ} {Λ : Finset (Fin n → ℕ)}
lemma measurableSup (Λ : Finset (Fin n → ℕ)) : Measurable (supDisc Λ) := by
  let _ : CompactSpace Disc := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_ciSup (f := fun z a => ‖discPoly Λ a z‖)
  · intro a
    have h : Continuous (discPoly Λ a) := by unfold discPoly; fun_prop
    exact (isCompact_range h.norm).bddAbove
  · intro z
    apply Continuous.lowerSemicontinuous
    unfold discPoly
    fun_prop

lemma measurableRatio (Λ : Finset (Fin n → ℕ)) (m : ℕ) :
    Measurable (fun a : ↥Λ → ℂ => ratio m a) := by
  unfold ratio
  refine Measurable.div ?_ (measurableSup Λ)
  fun_prop

lemma ratioScale (hm : 0 < m) (a : ↥Λ → ℂ) {c : ℂ} (hc : c ≠ 0) :
    ratio m (fun i => c * a i) = ratio m a := by
  have hsup : supDisc Λ (fun i => c * a i) = ‖c‖ * supDisc Λ a := by
    unfold supDisc
    rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
    apply iSup_congr
    intro z
    rw [← norm_mul]
    simp only [discPoly, Finset.mul_sum, mul_assoc]
  let q := 2 * (m : ℝ) / (m+1)
  let r := ((m : ℝ)+1)/(2*m)
  have hqr : q * r = 1 := by unfold q r; field_simp
  unfold ratio
  rw [hsup]
  simp only [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
  rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (norm_nonneg c), hqr, Real.rpow_one, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

noncomputable def direction (a : ↥Λ → ℂ) : ↥Λ → ℂ :=
  fun i => (Real.sqrt (energy a) : ℂ)⁻¹ * a i

lemma ratioDirection (hm : 0 < m) (a : ↥Λ → ℂ) :
    ratio m (direction a) = ratio m a := by
  by_cases h : energy a = 0
  · have ha : a = 0 := by
      ext1 i
      have hi : ‖a i‖ ^ 2 ≤ energy a :=
        Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (a i)])
    rw [ha]; congr 1; ext1 i; simp [direction]
  · have hp : 0 < energy a :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h)
    exact ratioScale hm a (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'))

/-- Directional law in (3.3b), expressed as the pushforward by normalization. -/
theorem directionLaw (hm : 0 < m) (ν : Measure (↥Λ → ℂ)) (t : ℝ) :
    ν {a | t < ratio m a} =
    (ν.map direction) {a | t < ratio m a} := by
  have hd : Measurable (direction (Λ := Λ)) := by
    unfold direction energy
    fun_prop
  rw [Measure.map_apply hd (measurableSet_lt measurable_const (measurableRatio Λ m))]
  simp only [Set.preimage_ofPred_eq, ratioDirection hm]
#print axioms measurableRatio
#print axioms directionLaw
end TypicalBH.Torus

open Finset

namespace TypicalBH.Torus
noncomputable section
variable {n : ℕ} {Λ : Finset (Fin n → ℕ)}

/-- The two coefficients can be aligned by changing only one coordinate. -/
theorem alignPair {p q : Fin n → ℕ} (hpq : p ≠ q) (a b : ℂ) :
    ∃ z : Fin n → Disc, ‖a * (∏ i, (z i : ℂ) ^ p i) +
      b * (∏ i, (z i : ℂ) ^ q i)‖ = ‖a‖ + ‖b‖ := by
  obtain ⟨j,hj⟩ : ∃ j, p j ≠ q j := by
    by_contra! h
    exact hpq (funext h)
  let u := Circle.exp a.arg
  let v := Circle.exp b.arg
  let k := (p j : ℤ) - q j
  have hk : k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj)
  let t := Complex.arg (↑(v / u) : ℂ) / (k : ℝ)
  let w := Circle.exp t
  have pow : w ^ k = v / u := by
    have e : Circle.exp (k • t) = w ^ k :=
      congrArg Additive.toMul (map_zsmul Circle.expHom k t)
    rw [← e, zsmul_eq_mul]
    unfold t
    rw [mul_div_cancel₀ _ (by exact_mod_cast hk : (k : ℝ) ≠ 0), Circle.exp_arg]
  have halign : u * w ^ p j = v * w ^ q j := by
    unfold k at pow
    rw [zpow_sub, zpow_natCast, zpow_natCast, ← div_eq_mul_inv] at pow
    calc
      _ = u * (w ^ p j / w ^ q j) * w ^ q j := by rw [mul_assoc, div_mul_cancel]
      _ = _ := by rw [pow, mul_div_cancel]
  let z : Fin n → Disc := fun i => ⟨↑(if i = j then w else 1 : Circle),
    by rw [Metric.mem_closedBall, dist_zero_right]; exact (Circle.norm_coe _).le⟩
  have prod (r : Fin n → ℕ) : (∏ i, (z i : ℂ) ^ r i) = (w : ℂ) ^ r j := by
    rw [prod_eq_single j]
    · simp [z]
    · intro i _ hi; simp [z,hi]
    · simp
  have pol (x : ℂ) (r : ℕ) : x * (w : ℂ) ^ r =
      (‖x‖ : ℂ) * ↑(Circle.exp x.arg * w ^ r : Circle) := by
    change x * (w : ℂ) ^ r = _ * Circle.coeHom (_ * _)
    rw [map_mul, map_pow, ← mul_assoc]
    change _ = (‖x‖ : ℂ) * ↑(Circle.exp x.arg) * (w : ℂ) ^ r
    rw [Circle.coe_exp x.arg, Complex.norm_mul_exp_arg_mul_I]
  refine ⟨z, ?_⟩
  rw [prod, prod, pol, pol b]
  change ‖(‖a‖ : ℂ) * ↑(u * w ^ p j) + (‖b‖ : ℂ) * ↑(v * w ^ q j)‖ = _
  rw [halign, ← add_mul, norm_mul, Circle.norm_coe, mul_one, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem ratioPair {m : ℕ} (hm : 0 < m) (hΛ : Λ.card = 2) (a : ↥Λ → ℂ) :
    ratio m a ≤ 1 := by
  classical
  obtain ⟨p,q,hpq,hU⟩ := Finset.card_eq_two.mp
    (show (univ : Finset ↥Λ).card = 2 by simp [hΛ])
  obtain ⟨z,hz⟩ := alignPair (show p.val ≠ q.val from fun e => hpq (Subtype.ext e)) (a p) (a q)
  have c : Continuous (discPoly Λ a) := by unfold discPoly; fun_prop
  let _ : CompactSpace Disc := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have h : ‖discPoly Λ a z‖ ≤ supDisc Λ a := le_ciSup (isCompact_range c.norm).bddAbove z
  unfold discPoly at h
  rw [hU, sum_pair hpq, hz] at h
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he : 1 ≤ 2 * (m : ℝ) / (m + 1) :=
    (one_le_div (by positivity)).mpr (by linarith)
  have hu := Real.rpow_add_rpow_le_add (norm_nonneg (a p)) (norm_nonneg (a q)) he
  rw [one_div, inv_div] at hu
  unfold ratio
  rcases (le_trans (by positivity : 0 ≤ ‖a p‖ + ‖a q‖) h).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [hU, sum_pair hpq, div_le_iff₀ h0, one_mul]
    exact hu.trans h

theorem ratioAtMostTwo {m : ℕ} (hm : 0 < m) (hΛ : Λ.card ≤ 2) (a : ↥Λ → ℂ) :
    ratio m a ≤ 1 := by
  rcases hΛ.eq_or_lt with h | h
  · exact ratioPair hm h a
  · have hc : (Λ.card : ℝ) ≤ 1 := by exact_mod_cast (show Λ.card ≤ 1 by omega)
    exact (ratioBound hm Λ a).trans (Real.rpow_le_one (by positivity) hc (by positivity))

#print axioms alignPair
#print axioms ratioPair
#print axioms ratioAtMostTwo
end
end TypicalBH.Torus


namespace TypicalBH
open Real

private lemma twiceLog {x : ℝ} (hx : 2 ≤ x) : 1 ≤ 2 * log x := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  linarith [log_le_log (by norm_num : (0 : ℝ) < 2) hx]

/-- The two bounds of (4.4). -/
theorem caseThreeThreshold {N m : ℝ} (hN : 3 ≤ N) (hm : 2 ≤ m)
    (hr : N ^ (1 / m) ≤ 2) :
    2 * N * log N / m ≤ 2 * N * (N ^ (1 / m) - 1) ∧
    2 * N * (N ^ (1 / m) - 1) ≤ 4 * N * log N / m := by
  have n : 0 < N := by linarith
  have m0 : 0 < m := by linarith
  rw [rpow_def_of_pos n, ← mul_div_assoc, mul_one] at hr ⊢
  let t := log N / m
  have t0 : 0 ≤ t := div_nonneg (log_nonneg (by linarith)) m0.le
  have h1 : t ≤ exp t - 1 := by linarith [add_one_le_exp t]
  have h2 : exp t - 1 ≤ 2 * t := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) (exp_pos t).le
    rw [exp_neg, mul_inv_cancel₀ (exp_pos t).ne'] at h
    nlinarith only [h, mul_le_mul_of_nonneg_right (show exp t ≤ 2 from hr) t0]
  constructor
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*N)).trans_eq
      (by unfold t; ring)

/-- Uniform decay after the loss of four powers of the cardinality. -/
theorem expAbsorbFourth {c N : ℝ} (hc : 0 < c) (hn : 0 ≤ N) :
    exp (-(c*N)) * N^4 ≤ (4/c)^4 := by
  have basic : N ≤ (4/c) * exp (c*N/4) := by
    calc
      N = (4/c) * (c*N/4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (c*N/4)])
        (by positivity)
  have h := pow_le_pow_left₀ hn basic 4
  rw [mul_pow, ← exp_nat_mul, show (↑(4:ℕ) : ℝ) * (c*N/4) = c*N by norm_num; ring] at h
  rw [exp_neg, inv_mul_eq_div, div_le_iff₀ (exp_pos _)]
  exact h

/-- The real-variable part of Case 3 after (4.3) and (3.33). -/
theorem caseThreeUniform {N m c x p q : ℝ} (hN : 3 ≤ N) (hm : 2 ≤ m)
    (hc : 0 < c) (hr : N ^ (1 / m) ≤ 2)
    (hx : x = 2 * N * (N ^ (1 / m) - 1))
    (hp : p ≤ 2 * exp (-(c*N)) * q) (hq : q ≤ 1)
    (hsmall : 0 < x → x ≤ 1 → q ≤ 2 * x^2 * log (exp 1 / x)) :
    p ≤ (192 * (4/c)^4) * log m / m^2 := by
  have hn : 0 < N := by linarith
  have hm0 : 0 < m := by linarith
  have hl := twiceLog hm
  have hl0 : 0 ≤ log m := by linarith
  obtain ⟨lo,hi⟩ := caseThreeThreshold hN hm hr
  rw [← hx] at lo hi
  have hmin : 1/m ≤ x := by
    apply le_trans _ lo
    apply div_le_div_of_nonneg_right _ hm0.le
    nlinarith [twiceLog (show 2 ≤ N by linarith)]
  have hx0 : 0 < x := (one_div_pos.mpr hm0).trans_le hmin
  have hu : x*m ≤ 4*N^2 := by
    have hlog := log_le_sub_one_of_pos hn
    exact ((le_div_iff₀ hm0).mp hi).trans (by nlinarith)
  have hs : (x*m)^2 ≤ (4*N^2)^2 := pow_le_pow_left₀ (by positivity) hu _
  have hb : q * m^2 ≤ 96 * N^4 * log m := by
    by_cases h : x ≤ 1
    · have hlog : log (exp 1 / x) ≤ 3 * log m := by
        rw [log_div (exp_pos _).ne' hx0.ne', log_exp]
        have ht := log_le_log (one_div_pos.mpr hm0) hmin
        rw [one_div, log_inv] at ht
        linarith
      calc
        _ ≤ (2*x^2 * (3*log m)) * m^2 :=
          mul_le_mul_of_nonneg_right ((hsmall hx0 h).trans
            (mul_le_mul_of_nonneg_left hlog (by positivity))) (sq_nonneg _)
        _ = 6 * (x*m)^2 * log m := by ring
        _ ≤ 6 * (4*N^2)^2 * log m := by gcongr
        _ = _ := by ring
    · have ha : m ≤ x*m := le_mul_of_one_le_left hm0.le (le_of_not_ge h)
      calc
        _ ≤ 1 * m^2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
        _ ≤ 6 * log m * (4*N^2)^2 := by
          exact mul_le_mul (by linarith) ((pow_le_pow_left₀ hm0.le ha 2).trans hs)
            (sq_nonneg _) (by positivity)
        _ = _ := by ring
  rw [le_div_iff₀ (by positivity : 0 < m^2)]
  calc
    _ ≤ 2 * exp (-(c*N)) * q * m^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ ≤ 2 * exp (-(c*N)) * (96 * N^4 * log m) := by
      rw [mul_assoc (2 * exp _) q]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 192 * (exp (-(c*N)) * N^4) * log m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (expAbsorbFourth hc hn.le) (by norm_num)) hl0

#print axioms caseThreeThreshold
#print axioms expAbsorbFourth
#print axioms caseThreeUniform

/-- Uniform upper estimate on the conditional bound supplied by Lemma 3.9. -/
theorem caseThreeConditional {N m : ℝ} (hN : 3 ≤ N)
    (hr : N ^ (1 / m) ≤ 2) :
    exp (-(N-2) * exp (-(2 * N ^ (1 + 1/m) / (N-2)))) ≤
      exp (-((exp (-12) / 3) * N)) := by
  have hn : 0 < N := by linarith
  have hn2 : 0 < N-2 := by linarith
  have h : 2 * N ^ (1 + 1/m) / (N-2) ≤ 12 := by
    rw [div_le_iff₀ hn2, rpow_add hn, rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hr hn.le]
  rw [exp_le_exp, neg_mul, neg_le_neg_iff]
  calc
    _ = N/3 * exp (-12) := by ring
    _ ≤ _ := mul_le_mul (by linarith) (exp_le_exp.mpr (neg_le_neg h))
      (exp_pos _).le hn2.le

#print axioms caseThreeConditional
end TypicalBH

namespace TypicalBH
open ProbabilityTheory MeasureTheory Real
variable {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem gaussianTail [Fintype ι] (g : ι → Ω → ℂ)
    (hg : ∀ i, Measurable (g i)) (hi : iIndepFun g ν)
    (he : ∀ i, ν.map (g i) = Small.complexGaussian) {c : ℝ} (hc : 1 < c) :
    let N := (Fintype.card ι : ℝ)
    ν.real {w | c*N < ∑ i, ‖g i w‖ ^ 2} ≤ exp (-N * (c-1-log c)) :=
  lemma33a g hg hi (fun i => Small.gaussian_squared_modulus (hg i) (he i)) hc

namespace Torus
/-- Case 3 after the radial and shifted small-ball estimates. -/
theorem caseThree {n m : ℕ} {Λ : Finset (Fin n → ℕ)} [Nontrivial ↥Λ]
    (hm : 2 ≤ m) (g : ↥Λ → Ω → ℂ)
    (hg : ∀ i, Measurable (g i)) (hi : iIndepFun g ν)
    (he : ∀ i, ν.map (g i) = Small.complexGaussian) :
    let N := (Fintype.card ↥Λ : ℝ)
    let D := N ^ (1 / (m : ℝ))
    let x := 2*N*(D-1)
    let a := fun w i => g i w
    let A := {w | 1 < ratio m (a w)}
    let S := fun w => energy (a w)
    3 ≤ N → D ≤ 2 →
    Integrable S ν → (∫ w, S w ∂ν) ≤ N →
    IndepSet A {w | S w ≤ 2*N} ν →
    (∀ p q, p ≠ q →
      ν.real {w | ‖g p w * g q w‖ ≤ x ∧ supDisc Λ (a w) ^ 2 ≤ 2*N*D} ≤
        exp (-(N-2)*exp (-(2*N^(1+1/(m:ℝ))/(N-2)))) *
          ν.real {w | ‖g p w * g q w‖ ≤ x}) →
    ν.real A ≤ (192 * (4/(exp (-12)/3))^4) * log m / (m:ℝ)^2 := by
  intro N D x a A S hn hd hint hmean hind hshift
  obtain ⟨p,q,hpq,h⟩ := twoCoordinates (Λ := Λ) (m := m) (by omega)
  have hs : ∀ w, 0 ≤ S w := fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have cut := radialCut (by linarith : 0 < N) hs hint hmean hind
  have sub : A ∩ {w | S w ≤ 2*N} ⊆
      {w | ‖g p w * g q w‖ ≤ x ∧ supDisc Λ (a w) ^ 2 ≤ 2*N*D} :=
    fun w hw => h (a w) hw.1 hw.2
  have hsmall := Small.lemma310_gaussian (hg p) (hg q) (hi.indepFun hpq) (he p) (he q) (x := x)
  refine caseThreeUniform hn (by exact_mod_cast hm : (2:ℝ) ≤ m)
    (by positivity : 0 < exp (-12)/3) hd rfl ?_ measureReal_le_one hsmall
  rw [mul_assoc]
  exact cut.trans (mul_le_mul_of_nonneg_left
    (((measureReal_mono sub).trans (hshift p q hpq)).trans
      (mul_le_mul_of_nonneg_right (caseThreeConditional hn hd) measureReal_nonneg)) (by norm_num))
#print axioms gaussianTail
#print axioms caseThree
end Torus
end TypicalBH

namespace TypicalBH
open MeasureTheory
variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'}

lemma incrementVariance {X Y : Ω → ℝ}
    (hx : Integrable (fun w => X w ^ 2) P) (hy : Integrable (fun w => Y w ^ 2) P)
    (hxy : Integrable (fun w => X w * Y w) P) :
    (∫ w, (X w - Y w)^2 ∂P) =
      (∫ w, X w ^ 2 ∂P) + (∫ w, Y w ^ 2 ∂P) - 2 * (∫ w, X w * Y w ∂P) := by
  simp_rw [show ∀ w, (X w - Y w)^2 = X w^2 + Y w^2 - 2*(X w * Y w) by intro; ring]
  rw [integral_sub (show Integrable (fun w => X w^2 + Y w^2) P from hx.add hy) (hxy.const_mul 2), integral_add hx hy, integral_const_mul]

/-- Covariance hypotheses of Lemma 3.6 imply the increment ordering for Slepian.
The vector with larger off-diagonal covariances comes first. -/
theorem slepianIncrements (X : ι → Ω → ℝ) (Y : ι → Ω' → ℝ)
    (ix : ∀ i j, Integrable (fun w => X i w * X j w) P)
    (iy : ∀ i j, Integrable (fun w => Y i w * Y j w) Q)
    (hv : ∀ i, (∫ w, X i w ^ 2 ∂P) = ∫ w, Y i w ^ 2 ∂Q)
    (hc : ∀ i j, i ≠ j → (∫ w, X i w * X j w ∂P) ≤ ∫ w, Y i w * Y j w ∂Q)
    (i j : ι) :
    (∫ w, (Y i w - Y j w)^2 ∂Q) ≤ ∫ w, (X i w - X j w)^2 ∂P := by
  by_cases h : i = j
  · subst j; simp
  have hx (k : ι) : Integrable (fun w => X k w ^ 2) P := by simpa [sq] using ix k k
  have hy (k : ι) : Integrable (fun w => Y k w ^ 2) Q := by simpa [sq] using iy k k
  rw [incrementVariance (hy i) (hy j) (iy i j), incrementVariance (hx i) (hx j) (ix i j),
    hv i, hv j]
  linarith [hc i j h]

theorem slepianLowerTail [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : Ω → ℝ) (Y : Ω' → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (t : ℝ) (h : Q {w | t < Y w} ≤ P {w | t < X w}) :
    P {w | X w ≤ t} ≤ Q {w | Y w ≤ t} := by
  have hx : {w | X w ≤ t} = {w | t < X w}ᶜ := by ext; simp
  have hy : {w | Y w ≤ t} = {w | t < Y w}ᶜ := by ext; simp
  rw [hx, hy, measure_compl (measurableSet_lt measurable_const hX) (measure_ne_top _ _),
    measure_compl (measurableSet_lt measurable_const hY) (measure_ne_top _ _),
    measure_univ, measure_univ]
  exact tsub_le_tsub_left h _
#print axioms slepianIncrements
#print axioms slepianLowerTail
end TypicalBH


namespace TypicalBH
open Real

private lemma halfLogTwo : 1 ≤ 2 * log 2 := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

/-- A uniform bound of the form (1.1) from an exponential tail in the degree. -/
theorem degreeExpTail {p k c m : ℝ} (hm : 2 ≤ m) (hk : 0 ≤ k) (hc : 0 < c)
    (hp : p ≤ k * exp (-(c*m))) :
    p ≤ (2*k*(2/c)^2) * log m / m^2 := by
  have hm0 : 0 < m := by linarith
  have hl : 1 ≤ 2 * log m := by
    linarith [halfLogTwo, log_le_log (by norm_num : (0 : ℝ) < 2) hm]
  have basic : m ≤ (2/c) * exp (c*m/2) := by
    calc
      m = (2/c) * (c*m/2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (c*m/2)])
        (by positivity)
  have h := pow_le_pow_left₀ hm0.le basic 2
  rw [mul_pow, ← exp_nat_mul, show (↑(2:ℕ) : ℝ) * (c*m/2) = c*m by norm_num; ring] at h
  rw [exp_neg, ← div_eq_mul_inv] at hp
  rw [le_div_iff₀ (by positivity : 0 < m^2)]
  calc
    _ ≤ (k / exp (c*m)) * m^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ ≤ (k / exp (c*m)) * ((2/c)^2 * exp (c*m)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = k * (2/c)^2 := by field_simp
    _ ≤ k * (2/c)^2 * (2*log m) := le_mul_of_one_le_right (by positivity) hl
    _ = _ := by ring

/-- Case 4 after applying (4.5) and the factor two in (4.1). -/
theorem caseFourDoubleExp {N p m : ℝ} (hN : 0 < N) (hm : 2 ≤ m)
    (hlo : 2 < N ^ (1/m)) (hhi : N ^ (1/m) < 1710)
    (hp : p ≤ 2 * exp (-N * exp (-2 * N ^ (1/m)))) :
    p ≤ 2 * exp (-(2^m * exp (-3420))) := by
  have hm0 : 0 < m := by linarith
  have hn : (2:ℝ)^m ≤ N := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hlo.le hm0.le
    rwa [← Real.rpow_mul hN.le, one_div, inv_mul_cancel₀ hm0.ne', Real.rpow_one] at h
  refine hp.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
  rw [neg_mul, neg_le_neg_iff]
  exact mul_le_mul hn (exp_le_exp.mpr (by linarith)) (exp_pos _).le hN.le

theorem caseFourUniform {N p m : ℝ} (hN : 0 < N) (hm : 2 ≤ m)
    (hlo : 2 < N ^ (1/m)) (hhi : N ^ (1/m) < 1710)
    (hp : p ≤ 2 * exp (-N * exp (-2 * N ^ (1/m)))) :
    p ≤ (2*2*(2/(exp (-3420)/2))^2) * log m / m^2 := by
  apply degreeExpTail hm (by norm_num) (by positivity)
  refine (caseFourDoubleExp hN hm hlo hhi hp).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num))
  have h : m/2 ≤ (2:ℝ)^m := by
    rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [halfLogTwo, add_one_le_exp (log 2 * m)]
  exact (show exp (-3420)/2*m = m/2*exp (-3420) by ring).le.trans
    (mul_le_mul_of_nonneg_right h (exp_pos _).le)

#print axioms degreeExpTail
#print axioms caseFourDoubleExp
#print axioms caseFourUniform
end TypicalBH


namespace TypicalBH.Frame
open Finset
open scoped ComplexConjugate
noncomputable section
variable {n L : ℕ} [NeZero L]

def root (L : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / L)
lemma prim (L : ℕ) [NeZero L] : IsPrimitiveRoot (root L) L :=
  Complex.isPrimitiveRoot_exp L (NeZero.ne _)

lemma unitProd {x : ℂ} (h : ‖x‖ = 1) : x * conj x = 1 := by
  rw [Complex.mul_conj, ← Complex.sq_norm, h]; simp

lemma oneDim {a b : ℕ} (ha : a < L) (hb : b < L) (hne : a ≠ b) :
    ∑ j : Fin L, (root L ^ j.val) ^ a * conj ((root L ^ j.val) ^ b) = 0 := by
  let r := root L ^ a * conj (root L ^ b)
  have hu : root L ^ b * conj (root L ^ b) = 1 := by
    apply unitProd; simp [norm_pow, (prim L).norm'_eq_one (NeZero.ne _)]
  have hr : r ≠ 1 := by
    intro h
    apply hne
    apply (prim L).pow_inj ha hb
    calc
      _ = root L ^ a * (root L ^ b * conj (root L ^ b)) := by rw [hu, mul_one]
      _ = r * root L ^ b := by unfold r; ring
      _ = _ := by rw [h,one_mul]
  have hrL : r ^ L = 1 := by
    unfold r
    rw [mul_pow, ← map_pow, pow_right_comm (root L) a L, pow_right_comm (root L) b L,
      (prim L).pow_eq_one]; simp
  calc
    _ = ∑ j : Fin L, r ^ j.val := by
      apply sum_congr rfl
      intro j _
      unfold r
      rw [mul_pow, ← map_pow, pow_right_comm (root L) a j.val, pow_right_comm (root L) b j.val]
    _ = 0 := by rw [Fin.sum_univ_eq_sum_range (fun i => r ^ i), geom_sum_eq hr, hrL]; simp

abbrev Grid (n L : ℕ) := Fin n → Fin L
def char (a : Fin n → ℕ) (z : Grid n L) : ℂ := ∏ i, (root L ^ (z i).val) ^ a i

lemma charNorm (a : Fin n → ℕ) (z : Grid n L) : ‖char a z‖ = 1 := by
  simp [char, norm_prod, norm_pow, (prim L).norm'_eq_one (NeZero.ne _)]

/-- Discrete orthogonality on the full grid of roots of unity (3.9). -/
theorem gridOrth {a b : Fin n → ℕ} (ha : ∀ i, a i < L) (hb : ∀ i, b i < L) :
    (∑ z : Grid n L, char a z * conj (char b z)) =
      if a = b then (Fintype.card (Grid n L) : ℂ) else 0 := by
  split_ifs with h
  · subst b
    simp [unitProd (charNorm _ _)]
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ b j := by by_contra! he; exact h (funext he)
  let f := fun (i : Fin n) (k : Fin L) =>
    (root L ^ k.val) ^ a i * conj ((root L ^ k.val) ^ b i)
  calc
    _ = ∑ z : Grid n L, ∏ i, f i (z i) := by
      simp only [char, f, map_prod, prod_mul_distrib]
    _ = ∏ i, ∑ k, f i k := (Fintype.prod_sum (κ := fun _ => Fin L) f).symm
    _ = 0 := prod_eq_zero (mem_univ j) (oneDim (ha j) (hb j) hj)

variable {Λ : Finset (Fin n → ℕ)} [Nonempty ↥Λ]
def scale (Λ : Finset (Fin n → ℕ)) : ℂ := (Real.sqrt (Fintype.card ↥Λ))⁻¹
def weight (Λ : Finset (Fin n → ℕ)) (L : ℕ) : ℝ :=
  (Fintype.card ↥Λ : ℝ) / Fintype.card (Grid n L)
def B (Λ : Finset (Fin n → ℕ)) (z : Grid n L) (x : ↥Λ → ℂ) : ℂ :=
  scale Λ * ∑ a : ↥Λ, x a * char a.val z
def Bstar (Λ : Finset (Fin n → ℕ)) (z : Grid n L) (y : ℂ) (a : ↥Λ) : ℂ :=
  scale Λ * y * conj (char a.val z)

lemma scaleSq : scale Λ * scale Λ * Fintype.card ↥Λ = 1 := by
  have hp : (Fintype.card ↥Λ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold scale
  rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  simpa using inv_mul_cancel₀ hp

theorem coisometry (z : Grid n L) (y : ℂ) : B Λ z (Bstar Λ z y) = y := by
  unfold B Bstar
  have h (a : ↥Λ) : scale Λ * y * conj (char a.val z) * char a.val z = scale Λ * y := by
    rw [mul_assoc, mul_comm (conj _), unitProd (charNorm _ _), mul_one]
  simp only [h, sum_const, card_univ, nsmul_eq_mul]
  calc
    _ = (scale Λ * scale Λ * Fintype.card ↥Λ) * y := by ring
    _ = y := by rw [scaleSq,one_mul]

theorem totalWeight (Λ : Finset (Fin n → ℕ)) (L : ℕ) [NeZero L] :
    ∑ _ : Grid n L, weight Λ L = (Fintype.card ↥Λ : ℝ) := by
  have hp : (Fintype.card (Grid n L) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_const, card_univ, nsmul_eq_mul, weight, mul_div_cancel₀ _ hp]

/-- Resolution of the identity (3.10) in coordinates. -/
theorem resolution (hΛ : ∀ a : ↥Λ, ∀ i, a.val i < L) (x : ↥Λ → ℂ) (a : ↥Λ) :
    ∑ z : Grid n L, (weight Λ L : ℂ) * Bstar Λ z (B Λ z x) a = x a := by
  have hp : (Fintype.card (Grid n L) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let w : ℂ := weight Λ L * scale Λ * scale Λ
  calc
    _ = w * ∑ z : Grid n L, ∑ b : ↥Λ,
        x b * (char b.val z * conj (char a.val z)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      unfold w B Bstar
      simp only [sum_mul, mul_sum]
      apply sum_congr rfl
      intro b _
      ring
    _ = w * (x a * Fintype.card (Grid n L)) := by
      rw [sum_comm]
      simp only [← mul_sum, gridOrth (hΛ _) (hΛ a), Subtype.val_inj, mul_ite, mul_zero]
      simp
    _ = (scale Λ * scale Λ * Fintype.card ↥Λ) * x a := by
      unfold w weight
      rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hp]
      ring
    _ = x a := by rw [scaleSq,one_mul]

omit [NeZero L] [Nonempty ↥Λ] in
lemma pairing (z : Grid n L) (x : ↥Λ → ℂ) (y : ℂ) :
    (∑ a : ↥Λ, Bstar Λ z y a * conj (x a)) = y * conj (B Λ z x) := by
  have hs : conj (scale Λ) = scale Λ := by simp [scale]
  unfold B Bstar
  simp only [map_mul, hs, map_sum, mul_sum]
  apply sum_congr rfl
  intro a _
  ring

theorem isometry (hΛ : ∀ a : ↥Λ, ∀ i, a.val i < L) (x : ↥Λ → ℂ) :
    (∑ z : Grid n L, weight Λ L * ‖B Λ z x‖ ^ 2) = ∑ a : ↥Λ, ‖x a‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj]
  calc
    _ = ∑ z : Grid n L, ∑ a : ↥Λ,
        (weight Λ L : ℂ) * Bstar Λ z (B Λ z x) a * conj (x a) := by
      apply sum_congr rfl
      intro z _
      simp only [mul_assoc, ← mul_sum, pairing]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul, resolution hΛ x]


theorem weightPositive : 0 < weight Λ L := by
  unfold weight
  exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)

omit [Nonempty ↥Λ] in
theorem sample (z : Grid n L) :
    ∃ w : Fin n → Torus.Disc, ∀ x : ↥Λ → ℂ, B Λ z x = scale Λ * Torus.discPoly Λ x w := by
  refine ⟨fun j => ⟨root L ^ (z j).val, ?_⟩, fun _ => rfl⟩
  simp [Metric.mem_closedBall, norm_pow, (prim L).norm'_eq_one (NeZero.ne _)]

def gridSize (Λ : Finset (Fin n → ℕ)) := Λ.sup (fun a => univ.sup a) + 1
instance (Λ : Finset (Fin n → ℕ)) : NeZero (gridSize Λ) := ⟨Nat.succ_ne_zero _⟩

omit [Nonempty ↥Λ] in
theorem gridSizeBound (a : ↥Λ) (i : Fin n) : a.val i < gridSize Λ :=
  Nat.lt_succ_of_le ((le_sup (f := a.val) (mem_univ i)).trans
    (le_sup (f := fun b => univ.sup b) a.property))

#print axioms gridOrth
#print axioms coisometry
#print axioms resolution
#print axioms totalWeight
#print axioms pairing
#print axioms isometry
#print axioms weightPositive
#print axioms sample
#print axioms gridSizeBound
end
end TypicalBH.Frame

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal

namespace TypicalBH.Radial
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

abbrev S (E : Type*) [NormedAddCommGroup E] := ↥(sphere (0 : E) 1)

/-- Normalization off the origin. At zero any fixed point of the sphere will do. -/
def direction (x : E) : S E := by
  classical
  exact if h : x ≠ 0 then (homeomorphUnitSphereProd E ⟨x, h⟩).1
    else (NormedSpace.sphere_nonempty.mpr (zero_le_one : (0 : ℝ) ≤ 1)).to_subtype.some

theorem direction_val {x : E} (hx : x ≠ 0) :
    (direction x : E) = ‖x‖⁻¹ • x := by
  rw [direction, dif_pos hx]
  simp only [homeomorphUnitSphereProd_apply_fst_coe]

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_direction : Measurable (direction : E → S E) := by
  apply measurable_of_measurable_on_compl_singleton 0
  have he : {x : E | x ≠ 0}.domRestrict direction =
      fun x => (homeomorphUnitSphereProd E x).1 := by
    funext x
    change direction x.val = _
    rw [direction, dif_pos (show x.val ≠ 0 from x.property)]
    rfl
  rw [he]
  exact (homeomorphUnitSphereProd E).measurable.fst

variable [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

def law (w : ℝ → ℝ≥0∞) : Measure E := μ.withDensity (fun x => w ‖x‖)

def uniformSphere : Measure (S E) := (μ.toSphere univ)⁻¹ • μ.toSphere

def radialMass (d : ℕ) (w : ℝ → ℝ≥0∞) (t : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ r : Ioi (0 : ℝ), t.indicator w r.val ∂Measure.volumeIoiPow (d - 1)

theorem rectangle {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {s : Set (S E)} {t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    law μ w (direction ⁻¹' s ∩ (fun x : E => ‖x‖) ⁻¹' t) =
      μ.toSphere s * radialMass (Module.finrank ℝ E) w t := by
  let F : S E × Ioi (0 : ℝ) → ℝ≥0∞ := fun p => s.indicator 1 p.1 * t.indicator w p.2.val
  have hst := (measurable_direction hs).inter (measurable_norm ht)
  unfold law
  rw [withDensity_apply _ hst, ← lintegral_indicator hst]
  have h' := μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
    (Homeomorph.measurableEmbedding _) F
  refine Eq.trans ?_ (h'.trans ?_)
  · conv_lhs => rw [← restrict_compl_singleton (μ := μ) (0 : E), ← lintegral_subtype_comap
      (measurableSet_singleton _).compl]
    apply lintegral_congr
    intro x
    have hdir : direction x.val = (homeomorphUnitSphereProd E x).1 :=
      by rw [direction, dif_pos (show x.val ≠ 0 from x.property)]
    by_cases ha : (homeomorphUnitSphereProd E x).1 ∈ s <;>
      by_cases hb : ‖x.val‖ ∈ t <;>
      simp [F, Set.indicator, Set.mem_preimage, hdir, ha, hb, homeomorphUnitSphereProd_apply_snd_coe]
  · unfold F radialMass
    rw [lintegral_prod_mul (g := fun r : Ioi (0 : ℝ) => t.indicator w r.val) (measurable_one.indicator hs).aemeasurable
      (((hw.indicator ht).comp measurable_subtype_coe).aemeasurable), lintegral_indicator_one hs]

variable {w : ℝ → ℝ≥0∞}

lemma total (hw : Measurable w) [IsProbabilityMeasure (law μ w)] :
    μ.toSphere univ * radialMass (Module.finrank ℝ E) w univ = 1 := by
  rw [← rectangle μ hw MeasurableSet.univ MeasurableSet.univ]
  simp

theorem direction_law (hw : Measurable w) [IsProbabilityMeasure (law μ w)] :
    (law μ w).map direction = uniformSphere μ := by
  ext s hs
  have hi := total μ hw
  have hr := ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hi)
  have hm := rectangle μ hw hs MeasurableSet.univ
  rw [preimage_univ, inter_univ, hr] at hm
  rw [Measure.map_apply measurable_direction hs, hm, uniformSphere,
    Measure.smul_apply, smul_eq_mul, mul_comm]

theorem direction_indep_norm (hw : Measurable w) [IsProbabilityMeasure (law μ w)] :
    IndepFun direction (fun x : E => ‖x‖) (law μ w) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have ha := rectangle μ hw hs MeasurableSet.univ
  have hb := rectangle μ hw MeasurableSet.univ ht
  rw [preimage_univ, inter_univ] at ha
  rw [preimage_univ, univ_inter] at hb
  rw [rectangle μ hw hs ht, ha, hb, mul_assoc, ← mul_assoc (radialMass _ _ _),
    mul_comm (radialMass _ _ univ), total μ hw, one_mul]

open Real

def gaussianWeight (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-(r^2)) / π ^ ((d : ℝ) / 2))

theorem measurable_weight (d : ℕ) : Measurable (gaussianWeight d) := by
  unfold gaussianWeight
  fun_prop

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Isotropic Gaussian of variance 1/2 per real coordinate. -/
def gaussian : Measure V := law volume (gaussianWeight (Module.finrank ℝ V))

instance gaussianProbability : IsProbabilityMeasure (gaussian V) := by
  have h : (∫ _x, (1 : ℝ) ∂gaussian V) = 1 := by
    unfold gaussian law
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun x : V => gaussianWeight (Module.finrank ℝ V) ‖x‖) ((measurable_weight _).comp measurable_norm)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have h0 (x : V) : 0 ≤ exp (-(‖x‖^2)) / π ^ ((Module.finrank ℝ V : ℝ) / 2) :=
      by positivity
    simp only [gaussianWeight, ENNReal.toReal_ofReal (h0 _), smul_eq_mul, mul_one]
    have he := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) (b := 1) one_pos
    simp only [neg_mul, one_mul, div_one] at he
    rw [integral_div, he, div_self (by positivity)]
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h
  constructor
  have hne : gaussian V univ ≠ ⊤ := by
    intro ht
    simp [ht] at h
  simpa [ENNReal.ofReal_toReal hne] using congrArg ENNReal.ofReal h

variable [Nontrivial V]

theorem gaussian_direction :
    (gaussian V).map direction = uniformSphere (volume : Measure V) := by
  let _ : IsProbabilityMeasure (law (volume : Measure V)
      (gaussianWeight (Module.finrank ℝ V))) := gaussianProbability V
  exact direction_law volume (measurable_weight _)

theorem gaussian_independence :
    IndepFun direction (fun x : V => ‖x‖) (gaussian V) := by
  let _ : IsProbabilityMeasure (law (volume : Measure V)
      (gaussianWeight (Module.finrank ℝ V))) := gaussianProbability V
  exact direction_indep_norm volume (measurable_weight _)

#print axioms gaussianProbability
#print axioms gaussian_direction
#print axioms gaussian_independence
end
end TypicalBH.Radial

open MeasureTheory ProbabilityTheory Set

namespace TypicalBH.Radial
open TypicalBH.Torus
noncomputable section
variable {n m : ℕ} {Λ : Finset (Fin n → ℕ)}
abbrev Coeff (Λ : Finset (Fin n → ℕ)) := EuclideanSpace ℂ ↥Λ
scoped instance coeffMeasurableSpace : MeasurableSpace (Coeff Λ) := borel (Coeff Λ)
scoped instance coeffBorelSpace : BorelSpace (Coeff Λ) := ⟨rfl⟩

def coeffs (a : Coeff Λ) : ↥Λ → ℂ := fun i => a i

lemma measurable_coeffs : Measurable (coeffs (Λ := Λ)) := by
  exact (PiLp.continuous_ofLp 2 (fun _ : ↥Λ => ℂ)).measurable

lemma coeff_energy (a : Coeff Λ) : energy (coeffs a) = ‖a‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

variable [Nonempty ↥Λ]

lemma gaussian_nonzero : ∀ᵐ a ∂gaussian (Coeff Λ), a ≠ 0 := by
  rw [ae_iff]
  apply withDensity_absolutelyContinuous
  simp

lemma ratio_direction_ae (hm : 0 < m) :
    (fun a : Coeff Λ => ratio m (coeffs (direction a).val)) =ᵐ[gaussian (Coeff Λ)]
      fun a => ratio m (coeffs a) := by
  filter_upwards [gaussian_nonzero] with a ha
  rw [direction_val ha]
  have h : coeffs (‖a‖⁻¹ • a) = fun i => (↑(‖a‖⁻¹) : ℂ) * coeffs a i := by
    funext i
    simp only [coeffs, PiLp.smul_apply, Complex.real_smul]
  rw [h]
  exact ratioScale hm (coeffs a)
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr ha)))

def sphereRatio (m : ℕ) (a : S (Coeff Λ)) : ℝ := ratio m (coeffs a.val)

omit [Nonempty ↥Λ] in
lemma measurable_sphereRatio (m : ℕ) :
    Measurable (sphereRatio (Λ := Λ) m) :=
  (measurableRatio Λ m).comp (measurable_coeffs.comp measurable_subtype_coe)

/-- Lemma 3.3(b) with normalized spherical measure. -/
theorem lemma33b (hm : 0 < m) (t : ℝ) :
    gaussian (Coeff Λ) {a | t < ratio m (coeffs a)} =
      uniformSphere (volume : Measure (Coeff Λ)) {a | t < sphereRatio m a} := by
  rw [← gaussian_direction, Measure.map_apply measurable_direction
    (measurableSet_lt measurable_const (measurable_sphereRatio m))]
  apply measure_congr
  filter_upwards [ratio_direction_ae (Λ := Λ) hm] with a ha
  change (t < ratio m (coeffs a)) = (t < ratio m (coeffs (direction a).val))
  rw [ha]

theorem ratio_energy_indep (hm : 0 < m) :
    IndepFun (fun a : Coeff Λ => ratio m (coeffs a))
      (fun a => energy (coeffs a)) (gaussian (Coeff Λ)) := by
  have h := (gaussian_independence (Coeff Λ)).comp (measurable_sphereRatio m)
    (show Measurable (fun x : ℝ => x^2) by fun_prop)
  exact h.congr (ratio_direction_ae hm)
    (Filter.Eventually.of_forall fun a => (coeff_energy a).symm)

theorem ratio_energy_event (hm : 0 < m) (t b : ℝ) :
    gaussian (Coeff Λ) ({a | t < ratio m (coeffs a)} ∩ {a | energy (coeffs a) ≤ b}) =
      gaussian (Coeff Λ) {a | t < ratio m (coeffs a)} *
      gaussian (Coeff Λ) {a | energy (coeffs a) ≤ b} :=
  (ratio_energy_indep (Λ := Λ) hm).measure_inter_preimage_eq_mul
    (Ioi t) (Iic b) measurableSet_Ioi measurableSet_Iic

#print axioms lemma33b
#print axioms ratio_energy_event
end
end TypicalBH.Radial


namespace TypicalBH
open Real

/-- The constant in (1.1) depends only on the threshold in (3.25) for η = 1. -/
noncomputable def constantA (m₀ : ℝ) : ℝ :=
  max (2*m₀^2) (max (192 * (4/(exp (-12)/3))^4)
    (max (2*2*(2/(exp (-3420)/2))^2) (2*4*(2/1)^2)))

private lemma logTwoLowerA : 1 ≤ 2 * log 2 := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

/-- Case 5 after Lemma 3.7. -/
theorem caseFiveUniform {m u p : ℝ} (hm : 2 ≤ m) (hu : 1710 ≤ u)
    (hp : p ≤ 4 * exp (-(u * 4^m / 1710))) :
    p ≤ (2*4*(2/1)^2) * log m / m^2 := by
  have hlog : 1 ≤ log 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [logTwoLowerA]
  have h : m ≤ (4:ℝ)^m := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 4)]
    nlinarith [add_one_le_exp (log 4 * m)]
  apply degreeExpTail hm (by norm_num) (by norm_num)
  refine hp.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num))
  rw [one_mul, le_div_iff₀ (by norm_num : (0:ℝ) < 1710), mul_comm m]
  exact mul_le_mul hu h (by linarith) (by linarith)

/-- Combine the five ranges in the proof of Theorem A. The third input is
the conclusion of the shifted estimate in Case 3, the fourth comes from
(4.5) and (4.1), and the last is (3.25). -/
theorem theoremAFromCases {N m₀ : ℕ} {m p : ℝ} (hm : 2 ≤ m) (hp : p ≤ 1)
    (h12 : N ≤ 2 → p ≤ 0)
    (h3 : 3 ≤ N → (N : ℝ) ^ (1/m) ≤ 2 →
      p ≤ (192 * (4/(exp (-12)/3))^4) * log m / m^2)
    (h4 : 2 < (N : ℝ) ^ (1/m) → (N : ℝ) ^ (1/m) < 1710 →
      p ≤ 2 * exp (-(N : ℝ) * exp (-2 * (N : ℝ) ^ (1/m))))
    (h5 : (m₀ : ℝ) ≤ m → 1710 ≤ (N : ℝ) ^ (1/m) →
      p ≤ 4 * exp (-((N : ℝ) ^ (1/m) * 4^m / 1710))) :
    p ≤ constantA m₀ * log m / m^2 := by
  have hm0 : 0 < m := by linarith
  have hl : 1 ≤ 2 * log m := by
    linarith [logTwoLowerA, log_le_log (by norm_num : (0:ℝ) < 2) hm]
  have mono (c : ℝ) (hc : c ≤ constantA m₀) (h : p ≤ c * log m / m^2) :
      p ≤ constantA m₀ * log m / m^2 :=
    h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (by linarith)) (sq_nonneg _))
  by_cases hm₀ : (m₀ : ℝ) ≤ m
  · by_cases hN : N ≤ 2
    · exact mono 0 (le_trans (by positivity : 0 ≤ 2*(m₀ : ℝ)^2) (le_max_left _ _))
        (by simpa using h12 hN)
    have hn : 3 ≤ N := by omega
    have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rcases le_or_gt ((N : ℝ) ^ (1/m)) 2 with hlo | hlo
    · exact mono _ ((le_max_left _ _).trans (le_max_right _ _)) (h3 hn hlo)
    rcases lt_or_ge ((N : ℝ) ^ (1/m)) 1710 with hhi | hhi
    · exact mono _ (((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)) (caseFourUniform hn0 hm hlo hhi (h4 hlo hhi))
    · exact mono _ (((le_max_right _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)) (caseFiveUniform hm hhi (h5 hm₀ hhi))
  · refine mono (2*(m₀ : ℝ)^2) (le_max_left _ _) (hp.trans ?_)
    rw [le_div_iff₀ (by positivity : 0 < m^2), one_mul]
    calc
      _ ≤ (m₀ : ℝ)^2 := pow_le_pow_left₀ hm0.le (le_of_not_ge hm₀) _
      _ ≤ (m₀ : ℝ)^2 * (2*log m) := le_mul_of_one_le_right (sq_nonneg _) hl
      _ = _ := by ring

#print axioms caseFiveUniform
#print axioms theoremAFromCases

/-- Numerical conclusion of Theorem A from the probabilistic bounds
(4.3), (3.33), (4.5) with (4.1), and (3.25), uniformly in N and m. -/
theorem theoremANumerical {N m₀ : ℕ} {m p : ℝ} (hm : 2 ≤ m) (hp : p ≤ 1)
    (h12 : N ≤ 2 → p ≤ 0)
    (h3 : 3 ≤ N → (N : ℝ) ^ (1/m) ≤ 2 →
      let x := 2 * (N : ℝ) * ((N : ℝ) ^ (1/m) - 1)
      ∃ q : ℝ, p ≤ 2 * exp (-(exp (-12)/3 * (N : ℝ))) * q ∧ q ≤ 1 ∧
        (0 < x → x ≤ 1 → q ≤ 2 * x^2 * log (exp 1 / x)))
    (h4 : 2 < (N : ℝ) ^ (1/m) → (N : ℝ) ^ (1/m) < 1710 →
      p ≤ 2 * exp (-(N : ℝ) * exp (-2 * (N : ℝ) ^ (1/m))))
    (h5 : (m₀ : ℝ) ≤ m → 1710 ≤ (N : ℝ) ^ (1/m) →
      p ≤ 4 * exp (-((N : ℝ) ^ (1/m) * 4^m / 1710))) :
    p ≤ constantA m₀ * log m / m^2 := by
  refine theoremAFromCases hm hp h12 ?_ h4 h5
  intro hn hu
  obtain ⟨q, hq, hq1, hs⟩ := h3 hn hu
  exact caseThreeUniform (by exact_mod_cast hn : (3 : ℝ) ≤ N) hm
    (by positivity : 0 < exp (-12)/3) hu rfl hq hq1 hs

#print axioms theoremANumerical
end TypicalBH

namespace TypicalBH.Torus
open Finset MeasureTheory Filter
noncomputable section
variable {n m : ℕ} {Λ : Finset (Fin n → ℕ)}

/-- The pointwise upper bound from Cauchy–Schwarz, with no restriction on the support. -/
theorem supDiscBound (a : ↥Λ → ℂ) :
    supDisc Λ a ≤ Real.sqrt Λ.card * Real.sqrt (energy a) := by
  let _ : Nonempty Disc := ⟨⟨0, by simp [Metric.mem_closedBall]⟩⟩
  apply ciSup_le
  intro z
  have h (j : Fin n) : ‖(z j : ℂ)‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using (z j).property
  calc
    _ ≤ ∑ i : ↥Λ, ‖a i * ∏ j, (z j : ℂ) ^ i.val j‖ := norm_sum_le _ _
    _ ≤ ∑ i : ↥Λ, ‖a i‖ := by
      apply sum_le_sum
      intro i _
      rw [norm_mul, norm_prod]
      apply mul_le_of_le_one_right (norm_nonneg _)
      apply prod_le_one (fun _ _ => norm_nonneg _)
      intro j _
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (h j)
    _ ≤ _ := by
      simpa [energy] using Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : ↥Λ => (1 : ℝ))
        (fun i => ‖a i‖)

theorem ratioLower (hm : 0 < m) (a : ↥Λ → ℂ) (ha : energy a = 1) :
    1 / Real.sqrt Λ.card ≤ ratio m a := by
  have hu := supDiscBound a
  rw [ha, Real.sqrt_one, mul_one] at hu
  have hl := (parsevalDisc Λ a).2
  change Real.sqrt (energy a) ≤ _ at hl
  rw [ha, Real.sqrt_one] at hl
  have hs : 0 < supDisc Λ a := zero_lt_one.trans_le hl
  refine (one_div_le_one_div_of_le hs hu).trans (div_le_div_of_nonneg_right ?_ hs.le)
  apply Real.one_le_rpow _ (by positivity)
  have hq : 2 * (m : ℝ) / (m + 1) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ha.ge.trans (sum_le_sum fun i _ => ?_)
  have hi : ‖a i‖ ^ 2 ≤ (1 : ℝ) := by
    rw [← ha]
    exact single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rcases (norm_nonneg (a i)).eq_or_lt with hz | hp
  · rw [← hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact Real.rpow_nonneg (le_refl _) _
  · rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hp (by nlinarith) hq
#print axioms supDiscBound
#print axioms ratioLower

open scoped Topology

/-- Theorem B, (ii) implies (i). The probability laws need only be carried by the unit spheres. -/
theorem theoremBnecessity {d : ℕ → ℕ} (S : ∀ j, Finset (Fin (d j) → ℕ))
    (ν : ∀ j, Measure (↥(S j) → ℂ)) [∀ j, IsProbabilityMeasure (ν j)]
    (hsphere : ∀ j, ∀ᵐ a ∂ν j, energy a = 1)
    (hconv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => (ν j).real {a | ε < ratio j a}) atTop (𝓝 0)) :
    Tendsto (fun j => (S j).card) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro K
  let ε := (1 / Real.sqrt ((K : ℝ) + 1)) / 2
  have hε : 0 < ε := by unfold ε; positivity
  have hlim := (hconv ε hε).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hlim, eventually_gt_atTop (0 : ℕ)] with j hj hj0
  by_contra! hcard
  have hall : {a | ε < ratio j (a : ↥(S j) → ℂ)} =ᶠ[ae (ν j)] Set.univ := by
    filter_upwards [hsphere j] with a ha
    have h1 := supDiscBound a
    rw [ha, Real.sqrt_one, mul_one] at h1
    have h2 := (parsevalDisc (S j) a).2
    change Real.sqrt (energy a) ≤ _ at h2
    rw [ha, Real.sqrt_one] at h2
    have hpos := zero_lt_one.trans_le (h2.trans h1)
    have hk : ((S j).card : ℝ) ≤ (K : ℝ) + 1 := by
      have hk' : ((S j).card : ℝ) < K := by exact_mod_cast hcard
      linarith
    have hlt : ε < ratio j a := by
      refine lt_of_lt_of_le ?_ (ratioLower hj0 a ha)
      exact (half_lt_self (by positivity : 0 < 1 / Real.sqrt ((K : ℝ) + 1))).trans_le
        (one_div_le_one_div_of_le hpos (Real.sqrt_le_sqrt hk))
    exact propext (iff_of_true hlt (Set.mem_univ a))
  have hone := measureReal_congr hall
  simp [Measure.real] at hone
  exact ne_of_lt hj hone

#print axioms theoremBnecessity
end
end TypicalBH.Torus

open Filter Topology MeasureTheory Real
namespace TypicalBH
/-- The two regimes in (5.2) and (5.3) need not occur on separate tails. -/
theorem theoremB_squeeze (N : ℕ → ℕ) (p : ℕ → ℝ) (ε : ℝ)
    (hN : Tendsto N atTop atTop) (hp : ∀ m, 0 ≤ p m)
    (small : ∀ᶠ m in atTop, (N m : ℝ) ^ (1/(m:ℝ)) < 1710 →
      p m ≤ 2 * exp (-(N m : ℝ) * exp (-(2 * (N m : ℝ)^(1/(m:ℝ)) / ε^2))))
    (large : ∀ᶠ m in atTop, 1710 ≤ (N m : ℝ) ^ (1/(m:ℝ)) →
      p m ≤ 4 * exp (-((N m : ℝ)^(1/(m:ℝ)) / 1710 * (4:ℝ)^m))) :
    Tendsto p atTop (𝓝 0) := by
  let c := exp (-(3420 / ε^2))
  have hn : Tendsto (fun m => (N m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have h1 : Tendsto (fun m => exp (-((N m : ℝ)*c))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hn.atTop_mul_const (exp_pos _)))
  have h2 : Tendsto (fun m : ℕ => exp (-((4:ℝ)^m))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)))
  have ht := (h1.const_mul 2).add (h2.const_mul 4)
  simp only [mul_zero, add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall hp) ?_ ht
  filter_upwards [small,large] with m hs hl
  rcases lt_or_ge ((N m : ℝ) ^ (1/(m:ℝ))) 1710 with h | h
  · refine (hs h).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [exp_le_exp, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)))) (by positivity)
  · refine (hl h).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [exp_le_exp, neg_le_neg_iff]
    exact le_mul_of_one_le_left (by positivity) ((one_le_div (by norm_num)).mpr h)
#print axioms theoremB_squeeze
end TypicalBH

namespace TypicalBH.Torus
open MeasureTheory ProbabilityTheory Real
variable {n m : ℕ} {Λ : Finset (Fin n → ℕ)}
theorem levelSet (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) (a : ↥Λ → ℂ)
    (ha : ε < ratio m a) (hr : energy a ≤ 2 * (Λ.card:ℝ)) :
    supDisc Λ a ^ 2 ≤ (2 * (Λ.card:ℝ)^(1/(m:ℝ)) / ε^2) * Λ.card := by
  have hb := (Real.sqrt_nonneg _).trans (parsevalDisc Λ a).2
  unfold ratio at ha
  have hp : 0 < supDisc Λ a := hb.lt_of_ne fun he => by
    rw [← he, div_zero] at ha
    linarith
  rw [lt_div_iff₀ hp] at ha
  have hc := coefficientBound hm a
  rw [Fintype.card_coe] at hc
  have hu : ε * supDisc Λ a ≤ (Λ.card:ℝ)^(1/(2*(m:ℝ))) * Real.sqrt (energy a) :=
    ha.le.trans hc
  have h := pow_le_pow_left₀ (mul_nonneg hε.le hb) hu 2
  have hs : 0 ≤ energy a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [mul_pow, mul_pow, Real.sq_sqrt hs, ← Real.rpow_mul_natCast (Nat.cast_nonneg Λ.card),
    show (1 / (2 * (m : ℝ))) * (↑(2:ℕ) : ℝ) = 1 / (m : ℝ) by push_cast; ring] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (Λ.card:ℝ)^(1/(m:ℝ)))]
#print axioms levelSet
end TypicalBH.Torus

namespace TypicalBH.Radial
open MeasureTheory ProbabilityTheory Real TypicalBH.Torus
variable {n m : ℕ} {Λ : Finset (Fin n → ℕ)}
theorem gaussianMomentHalf (Λ : Finset (Fin n → ℕ)) :
    (∫ a : Coeff Λ, exp (‖a‖^2 / 2) ∂gaussian (Coeff Λ)) = (2:ℝ)^Λ.card := by
  have cdim : Module.finrank ℝ ℂ = 2 := by rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  have dim : Module.finrank ℝ (Coeff Λ) = 2 * Λ.card := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Coeff Λ), cdim,
      finrank_euclideanSpace, Fintype.card_coe]
  unfold gaussian law
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun x : Coeff Λ => gaussianWeight (Module.finrank ℝ (Coeff Λ)) ‖x‖)
      ((measurable_weight _).comp measurable_norm)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have eq (a : Coeff Λ) :
      (gaussianWeight (Module.finrank ℝ (Coeff Λ)) ‖a‖).toReal • exp (‖a‖^2/2) =
        exp (-(1/2:ℝ)*‖a‖^2) / π ^ Λ.card := by
    rw [gaussianWeight, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        div_mul_eq_mul_div, ← exp_add, dim]
    push_cast
    rw [show (2 * (Λ.card:ℝ)) / 2 = Λ.card by ring, Real.rpow_natCast]
    ring_nf
  simp_rw [eq]
  rw [integral_div, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0:ℝ)<1/2), dim]
  push_cast
  rw [show (2 * (Λ.card:ℝ)) / 2 = Λ.card by ring, Real.rpow_natCast, ← div_pow,
    show π / (1/2) / π = 2 by field_simp [pi_ne_zero]]
#print axioms gaussianMomentHalf

theorem radiusHalf (hΛ : 3 ≤ Λ.card) :
    1 / 2 ≤ (gaussian (Coeff Λ)).real {a | energy (coeffs a) ≤ 2 * Λ.card} := by
  let ν := gaussian (Coeff Λ)
  let Y := fun a : Coeff Λ => exp (‖a‖^2 / 2)
  have hi : Integrable Y ν := by
    by_contra hn
    have bad := (integral_undef hn).symm.trans (gaussianMomentHalf Λ)
    exact (by positivity : 0 < (2:ℝ)^Λ.card).ne bad
  let H := {a : Coeff Λ | energy (coeffs a) ≤ 2 * Λ.card}
  let T := {a : Coeff Λ | exp Λ.card ≤ Y a}
  have ht : exp Λ.card * ν.real T ≤ (2:ℝ)^Λ.card :=
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
      (fun a => (exp_pos _).le)) hi _).trans_eq (gaussianMomentHalf Λ)
  have hp : ν.real T ≤ 1/2 := by
    have he : (8:ℝ)/3 ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    have hb : 2 / exp 1 ≤ (3:ℝ)/4 := (div_le_iff₀ (exp_pos 1)).mpr (by linarith)
    have hz : (2 / exp 1)^Λ.card ≤ (1:ℝ)/2 :=
      (pow_le_pow_left₀ (by positivity) hb Λ.card).trans
        ((pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) hΛ).trans (by norm_num))
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (exp_pos _)] at hz
    exact le_of_mul_le_mul_left (ht.trans (by linarith)) (exp_pos _)
  have hu : H ∪ T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    by_cases h : energy (coeffs a) ≤ 2 * Λ.card
    · exact Or.inl h
    · rw [coeff_energy] at h
      exact Or.inr (exp_le_exp.mpr (by linarith : (Λ.card:ℝ) ≤ ‖a‖^2/2))
  have h := measureReal_union_le (μ := ν) H T
  rw [hu, probReal_univ] at h
  change 1/2 ≤ ν.real H
  linarith
#print axioms radiusHalf
end TypicalBH.Radial

namespace TypicalBH.Radial
open TypicalBH.Torus MeasureTheory Real
variable {n m : ℕ} {Λ : Finset (Fin n → ℕ)} [Nonempty ↥Λ]
noncomputable def sphereTail (Λ : Finset (Fin n → ℕ)) (m : ℕ) (ε : ℝ) :=
  (uniformSphere (volume : Measure (Coeff Λ))).real {a | ε < sphereRatio m a}

theorem centeredTransfer (hm : 0 < m) (hn : 3 ≤ Λ.card) {ε : ℝ} (he : 0 < ε) :
    let N := (Λ.card : ℝ)
    let s := 2 * N ^ (1/(m:ℝ)) / ε^2
    (gaussian (Coeff Λ)).real {a | supDisc Λ (coeffs a)^2 ≤ s*N} ≤ exp (-N * exp (-s)) →
    sphereTail Λ m ε ≤ 2 * exp (-N * exp (-s)) := by
  intro N s h
  let ν := gaussian (Coeff Λ)
  let A := {a : Coeff Λ | ε < ratio m (coeffs a)}
  let H := {a : Coeff Λ | energy (coeffs a) ≤ 2*N}
  have eq : ν.real (A ∩ H) = ν.real A * ν.real H := by
    exact (congrArg ENNReal.toReal (ratio_energy_event (Λ := Λ) hm ε (2*N))).trans
      ENNReal.toReal_mul
  have sub : A ∩ H ⊆ {a | supDisc Λ (coeffs a)^2 ≤ s*N} :=
    fun a ha => levelSet hm he (coeffs a) ha.1 ha.2
  have bound := (measureReal_mono (μ := ν) sub).trans h
  rw [eq] at bound
  unfold sphereTail Measure.real
  rw [← lemma33b hm]
  change ν.real A ≤ _
  have half : 1/2 ≤ ν.real H := radiusHalf hn
  linarith [mul_le_mul_of_nonneg_left half (measureReal_nonneg (μ := ν) (s := A))]
#print axioms centeredTransfer
end TypicalBH.Radial

namespace TypicalBH.Radial
open TypicalBH.Torus MeasureTheory Real Filter Topology
variable {n : ℕ} (Λ : Finset (Fin n → ℕ)) [Nonempty ↥Λ]
noncomputable def sphericalCoeffs : Measure (↥Λ → ℂ) :=
  (gaussian (Coeff Λ)).map (fun a => coeffs (direction a).val)
lemma measurableNormalized :
    Measurable (fun a : Coeff Λ => coeffs (direction a).val) :=
  measurable_coeffs.comp (measurable_subtype_coe.comp measurable_direction)
instance sphericalCoeffs_prob : IsProbabilityMeasure (sphericalCoeffs Λ) :=
  ⟨by unfold sphericalCoeffs; rw [Measure.map_apply (measurableNormalized Λ) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
lemma sphericalEnergy : ∀ᵐ a ∂sphericalCoeffs Λ, energy a = 1 := by
  apply (ae_map_iff (measurableNormalized Λ).aemeasurable
    (measurableSet_eq_fun (by unfold energy; fun_prop) measurable_const)).mpr
  filter_upwards with a
  rw [coeff_energy, mem_sphere_zero_iff_norm.mp (direction a).property, one_pow]
lemma sphericalTailEq (m : ℕ) (ε : ℝ) :
    (sphericalCoeffs Λ).real {a | ε < ratio m a} = sphereTail Λ m ε := by
  unfold sphericalCoeffs sphereTail Measure.real
  rw [Measure.map_apply (measurableNormalized Λ)
    (measurableSet_lt measurable_const (measurableRatio Λ m)), ← gaussian_direction,
    Measure.map_apply measurable_direction (measurableSet_lt measurable_const (measurable_sphereRatio m))]
  rfl

theorem sphereNecessity {d : ℕ → ℕ} (L : ∀ j, Finset (Fin (d j) → ℕ))
    [∀ j, Nonempty ↥(L j)]
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun j => sphereTail (L j) j ε) atTop (𝓝 0)) :
    Tendsto (fun j => (L j).card) atTop atTop := by
  apply theoremBnecessity L (fun j => sphericalCoeffs (L j)) (fun j => sphericalEnergy (L j))
  intro ε he
  simp_rw [sphericalTailEq]
  exact hc ε he
#print axioms sphereNecessity
end TypicalBH.Radial

namespace TypicalBH.Radial
open TypicalBH.Torus MeasureTheory Real Filter Topology
/-- Theorem B reduced to the centered case of (3.8) and the large-support bound (3.25). -/
theorem theoremBFromBounds {d : ℕ → ℕ} (L : ∀ j, Finset (Fin (d j) → ℕ))
    [∀ j, Nonempty ↥(L j)]
    (center : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      let N := ((L m).card : ℝ)
      let s := 2*N^(1/(m:ℝ))/ε^2
      3 ≤ (L m).card → N^(1/(m:ℝ)) < 1710 →
      (gaussian (Coeff (L m))).real {a | supDisc (L m) (coeffs a)^2 ≤ s*N} ≤
        exp (-N * exp (-s)))
    (large : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      let D := ((L m).card:ℝ)^(1/(m:ℝ))
      1710 ≤ D →
      (gaussian (Coeff (L m))).real {a | ε < ratio m (coeffs a)} ≤
        4 * exp (-(D/1710 * (4:ℝ)^m))) :
    Tendsto (fun j => (L j).card) atTop atTop ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j => sphereTail (L j) j ε) atTop (𝓝 0) := by
  refine ⟨?_, sphereNecessity L⟩
  intro hn ε he
  apply theoremB_squeeze (fun j => (L j).card) _ ε hn (fun _ => measureReal_nonneg)
  · filter_upwards [center ε he, hn.eventually (eventually_ge_atTop 3),
      eventually_gt_atTop 0] with m h h3 hm
    exact fun hd => centeredTransfer hm h3 he (h h3 hd)
  · filter_upwards [large ε he, eventually_gt_atTop 0] with m h hm
    intro hd
    unfold Measure.real
    rw [← lemma33b hm]
    exact h hd
#print axioms theoremBFromBounds
end TypicalBH.Radial

section

open TypicalBH.Radial Finset
open scoped ComplexConjugate

namespace TypicalBH.Frame
noncomputable section
variable {n L : ℕ} {Λ : Finset (Fin n → ℕ)}

def frameVector (Λ : Finset (Fin n → ℕ)) (z : Grid n L) : Coeff Λ :=
  (EuclideanSpace.equiv ↥Λ ℂ).symm (Bstar Λ z 1)

def analysisMap (Λ : Finset (Fin n → ℕ)) (z : Grid n L) : Coeff Λ →L[ℂ] ℂ :=
  innerSL ℂ (frameVector Λ z)

lemma analysisMap_apply (z : Grid n L) (x : Coeff Λ) :
    analysisMap Λ z x = B Λ z (coeffs x) := by
  rw [analysisMap, innerSL_apply_apply, PiLp.inner_apply]
  change (∑ i : ↥Λ, coeffs x i * conj (Bstar Λ z 1 i)) = _
  have hs : conj (scale Λ) = scale Λ := by simp [scale]
  simp only [Bstar, B, mul_one, map_mul, hs, starRingEnd_self_apply, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

variable [NeZero L] [Nonempty ↥Λ]

lemma frameVector_norm (z : Grid n L) : ‖frameVector Λ z‖ = 1 := by
  have h : inner (𝕜 := ℂ) (frameVector Λ z) (frameVector Λ z) = (1 : ℂ) := by
    rw [← innerSL_apply_apply]
    change analysisMap Λ z (frameVector Λ z) = _
    rw [analysisMap_apply]
    exact coisometry z (1 : ℂ)
  have hs := @InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ (frameVector Λ z)
  rw [h] at hs
  change ‖frameVector Λ z‖ ^ 2 = 1 at hs
  nlinarith [norm_nonneg (frameVector Λ z)]

theorem analysisMap_norm (z : Grid n L) : ‖analysisMap Λ z‖ = 1 := by
  rw [analysisMap, innerSL_apply_norm, frameVector_norm]

theorem analysisMap_isometry (hΛ : ∀ a : ↥Λ, ∀ i, a.val i < L) (x : Coeff Λ) :
    ∑ z : Grid n L, weight Λ L * ‖analysisMap Λ z x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [analysisMap_apply]
  exact (isometry hΛ (coeffs x)).trans (coeff_energy x)


theorem sampleEvent {s : ℝ} (hs : 0 ≤ s) (a : Coeff Λ)
    (ha : Torus.supDisc Λ (coeffs a) ^ 2 ≤ s ^ 2 * Λ.card) (z : Grid n L) :
    ‖analysisMap Λ z a‖ ≤ s := by
  obtain ⟨w,hw⟩ := sample (Λ := Λ) z
  rw [analysisMap_apply, hw, norm_mul]
  have c : Continuous (Torus.discPoly Λ (coeffs a)) := by
    unfold Torus.discPoly
    fun_prop
  let _ : CompactSpace Torus.Disc := isCompact_iff_compactSpace.mp
    (isCompact_closedBall (0 : ℂ) 1)
  have hbound : ‖Torus.discPoly Λ (coeffs a) w‖ ≤ Torus.supDisc Λ (coeffs a) :=
    le_ciSup (isCompact_range c.norm).bddAbove w
  have hscale : ‖scale Λ‖ * ‖scale Λ‖ * Λ.card = 1 := by
    have h := congrArg norm (scaleSq (Λ := Λ))
    simpa only [norm_mul, Fintype.card_coe, Complex.norm_natCast, norm_one] using h
  have hsquare := (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans ha
  have hprod := mul_le_mul_of_nonneg_left hsquare (sq_nonneg ‖scale Λ‖)
  have hfinal : (‖scale Λ‖ * ‖Torus.discPoly Λ (coeffs a) w‖)^2 ≤ s^2 := by
    rw [mul_pow]
    refine hprod.trans_eq ?_
    rw [sq ‖scale Λ‖, mul_left_comm, hscale, mul_one]
  exact le_of_sq_le_sq hfinal hs

theorem blHypotheses (hΛ : ∀ a : ↥Λ, ∀ i, a.val i < L) :
    (∀ _ : Grid n L, 0 ≤ weight Λ L) ∧
    (∀ z : Grid n L, ‖analysisMap Λ z‖ = 1) ∧
    (∀ x : Coeff Λ, ∑ z : Grid n L, weight Λ L * ‖analysisMap Λ z x‖ ^ 2 = ‖x‖ ^ 2) :=
  ⟨fun _ => weightPositive.le, analysisMap_norm, analysisMap_isometry hΛ⟩

#print axioms analysisMap_apply
#print axioms analysisMap_norm
#print axioms analysisMap_isometry
#print axioms sampleEvent
#print axioms blHypotheses
end
end TypicalBH.Frame
end

section
open MeasureTheory Set Real
open scoped ENNReal

namespace TypicalBH.Disk
open TypicalBH.Small
noncomputable section

/-- The centered planar factor in the normalized Brascamp–Lieb integral. -/
def factor (s : ℝ) : ℂ → ℝ≥0∞ :=
  {z : ℂ | ‖z‖ ≤ s}.indicator (fun z => ENNReal.ofReal (exp (-(‖z‖^2)) / π))

lemma measurable_factor (s : ℝ) : Measurable (factor s) :=
  Measurable.indicator (by fun_prop) (measurableSet_le measurable_norm measurable_const)

theorem integral_factor {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ z : ℂ, factor s z) = ENNReal.ofReal (1 - exp (-(s^2))) := by
  have h := cdf gaussian_unitExp (sq_nonneg s)
  change (∫ v, (Iic (s^2)).indicator 1 v ∂complexGaussian.map (fun z : ℂ => ‖z‖^2)) = _ at h
  rw [integral_indicator_one measurableSet_Iic, measureReal_def, Measure.map_apply (by fun_prop)
    measurableSet_Iic] at h
  have he : (fun z : ℂ => ‖z‖^2) ⁻¹' (Iic (s^2)) = {z | ‖z‖ ≤ s} := by
    ext z
    exact sq_le_sq₀ (norm_nonneg _) hs
  rw [he] at h
  have hm : MeasurableSet {z : ℂ | ‖z‖ ≤ s} := measurableSet_le measurable_norm measurable_const
  rw [← h, ENNReal.ofReal_toReal (measure_ne_top _ _), complexGaussian,
    withDensity_apply _ hm, factor, lintegral_indicator hm]

variable {ι : Type*} [Fintype ι]

lemma prod_rpow {A : ℝ≥0∞} (h0 : A ≠ 0) (ht : A ≠ ⊤) (c : ι → ℝ) :
    (∏ i, A ^ c i) = A ^ (∑ i, c i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ENNReal.rpow_add _ _ h0 ht, ih]

theorem weighted_product {s : ℝ} (hs : 0 < s) {N : ℕ}
    {c : ι → ℝ} (hc : ∑ i, c i = (N : ℝ)) :
    (∏ i, (∫⁻ z : ℂ, factor s z) ^ c i) = ENNReal.ofReal ((1 - exp (-(s^2))) ^ N) := by
  have hp : 0 < 1 - exp (-(s^2)) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (pow_pos hs 2)))
  simp_rw [integral_factor hs.le]
  rw [prod_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, hc,
    ENNReal.rpow_natCast, ENNReal.ofReal_pow hp.le]

theorem exp_bound (s : ℝ) (N : ℕ) :
    (1 - exp (-(s^2))) ^ N ≤ exp (-(N : ℝ) * exp (-(s^2))) := by
  have h : 0 ≤ 1 - exp (-(s^2)) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg s)))
  rw [neg_mul, ← mul_neg, exp_nat_mul]
  exact pow_le_pow_left₀ h (by linarith [add_one_le_exp (-exp (-(s^2)))]) N

theorem weighted_bound {s : ℝ} (hs : 0 < s) {N : ℕ}
    {c : ι → ℝ} (hc : ∑ i, c i = (N : ℝ)) :
    (∏ i, (∫⁻ z : ℂ, factor s z) ^ c i) ≤
      ENNReal.ofReal (exp (-(N : ℝ) * exp (-(s^2)))) := by
  rw [weighted_product hs hc]
  exact ENNReal.ofReal_le_ofReal (exp_bound s N)

#print axioms integral_factor
#print axioms weighted_product
#print axioms weighted_bound
end
end TypicalBH.Disk
end

section
open MeasureTheory Real Set Metric
open scoped ENNReal

namespace TypicalBH.Disk
noncomputable section

def shifted (s : ℝ) (b : ℂ) : ℂ → ℝ≥0∞ :=
  {z : ℂ | ‖z‖ ≤ s}.indicator (fun z => ENNReal.ofReal (exp (-(‖z-b‖^2)) / π))

lemma measurable_shifted (s : ℝ) (b : ℂ) : Measurable (shifted s b) :=
  Measurable.indicator (by fun_prop) (measurableSet_le measurable_norm measurable_const)

/-- Compare the shifted and centered discs at the boundary density. -/
theorem shifted_le {s : ℝ} (hs : 0 ≤ s) (b : ℂ) :
    (∫⁻ z, shifted s b z) ≤ ∫⁻ z, factor s z := by
  let D := {z : ℂ | ‖z‖ ≤ s}
  let c := ENNReal.ofReal (exp (-(s^2)) / π)
  let h := D.indicator (fun _ => c)
  have hD : MeasurableSet D := measurableSet_le measurable_norm measurable_const
  have hm : Measurable h := measurable_const.indicator hD
  have ht : (∫⁻ z, h z) ≠ ⊤ := by
    unfold h
    rw [lintegral_indicator hD, setLIntegral_const]
    have hd : D = closedBall (0 : ℂ) s := by ext z; simp [D]
    rw [hd]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  have mono (z : ℂ) : shifted s b z + h (z-b) ≤ factor s (z-b) + h z := by
    by_cases h1 : ‖z‖ ≤ s <;> by_cases h2 : ‖z-b‖ ≤ s <;>
      simp [shifted, factor, h, D, h1, h2]
    · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ hs (le_of_not_ge h2) 2))) pi_pos.le)
    · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) h2 2))) pi_pos.le)
  have hi := lintegral_mono (μ := volume) mono
  rw [lintegral_add_left (measurable_shifted s b), lintegral_add_right _ hm,
    lintegral_sub_right_eq_self h, lintegral_sub_right_eq_self (factor s)] at hi
  exact ENNReal.le_of_add_le_add_right ht hi

theorem shifted_product {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 < s)
    {N : ℕ} {c : ι → ℝ} (hn : ∀ i, 0 ≤ c i) (hc : ∑ i, c i = (N : ℝ))
    (b : ι → ℂ) :
    (∏ i, (∫⁻ z, shifted s (b i) z) ^ c i) ≤ ENNReal.ofReal ((1 - exp (-(s^2))) ^ N) := by
  rw [← weighted_product hs hc]
  exact Finset.prod_le_prod' fun i _ => ENNReal.rpow_le_rpow (shifted_le hs.le (b i)) (hn i)

#print axioms shifted_le
#print axioms shifted_product
end
end TypicalBH.Disk
end

section
namespace TypicalBH.Frame
open TypicalBH.Radial MeasureTheory Real
open scoped ENNReal
variable {n L : ℕ} [NeZero L] (Λ : Finset (Fin n → ℕ)) [Nonempty ↥Λ]

theorem densityFactor (hΛ : ∀ a : ↥Λ, ∀ i, a.val i < L) (a : Coeff Λ) :
    gaussianWeight (Module.finrank ℝ (Coeff Λ)) ‖a‖ =
    ∏ z : Grid n L, (ENNReal.ofReal (exp (-(‖B Λ z (coeffs a)‖^2)) / π)) ^ weight Λ L := by
  have cdim : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  have dim : Module.finrank ℝ (Coeff Λ) = 2 * Fintype.card ↥Λ := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Coeff Λ), cdim, finrank_euclideanSpace]
  have identity := isometry (Λ := Λ) hΛ (coeffs a)
  rw [← show Torus.energy (coeffs a) = ∑ i, ‖coeffs a i‖^2 from rfl, coeff_energy] at identity
  have hp (z : Grid n L) :
      ENNReal.ofReal (exp (-(‖B Λ z (coeffs a)‖^2)) / π) ^ weight Λ L =
      ENNReal.ofReal (exp (-(weight Λ L * ‖B Λ z (coeffs a)‖^2) - weight Λ L * log π)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (weightPositive (Λ := Λ)).le,
      Real.rpow_def_of_pos (by positivity), log_div (by positivity) pi_ne_zero, log_exp]
    ring_nf
  simp_rw [hp]
  rw [← ENNReal.ofReal_prod_of_nonneg (by intros; positivity), ← Real.exp_sum,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, identity, ← Finset.sum_mul,
    totalWeight, exp_sub, Real.exp_nat_mul, exp_log pi_pos, gaussianWeight, dim]
  push_cast
  rw [show 2 * (Fintype.card ↥Λ : ℝ) / 2 = Fintype.card ↥Λ by ring, Real.rpow_natCast]
#print axioms densityFactor
end TypicalBH.Frame
end

section

namespace TypicalBH.Frame
open MeasureTheory TypicalBH.Radial Real
open scoped ENNReal
variable {n : ℕ} (Λ : Finset (Fin n → ℕ)) [Nonempty ↥Λ]

/-- Specialization of the complex scalar-target geometric Brascamp–Lieb inequality. -/
def GeometricInput : Prop :=
  ∀ (T : Grid n (gridSize Λ) → (Coeff Λ →L[ℂ] ℂ))
    (c : Grid n (gridSize Λ) → ℝ), (∀ i, 0 ≤ c i) → (∀ i, ‖T i‖ = 1) →
    (∀ x, ∑ i, c i * ‖T i x‖^2 = ‖x‖^2) →
    ∀ f : Grid n (gridSize Λ) → ℂ → ℝ≥0∞, (∀ i, Measurable (f i)) →
    (∫⁻ x, ∏ i, (f i (T i x)) ^ c i) ≤ ∏ i, (∫⁻ y, f i y) ^ c i

/-- The centered bound (4.5), conditional only on the geometric inequality. -/
theorem centeredBL (hBL : GeometricInput Λ) {s : ℝ} (hs : 0 < s) :
    (gaussian (Coeff Λ)).real {a | Torus.supDisc Λ (coeffs a)^2 ≤ s^2 * Λ.card} ≤
      exp (-(Λ.card : ℝ) * exp (-(s^2))) := by
  let L := gridSize Λ
  have hΛ : ∀ a : ↥Λ, ∀ i, a.val i < L := gridSizeBound
  obtain ⟨hc,hB,hI⟩ := blHypotheses hΛ
  have h := hBL _ _ hc hB hI (fun _ => Disk.factor s) (fun _ => Disk.measurable_factor s)
  have hw : ∑ _ : Grid n L, weight Λ L = (Λ.card : ℝ) := by
    simpa only [Fintype.card_coe] using totalWeight Λ L
  have bound := h.trans (Disk.weighted_bound hs hw)
  let E := {a : Coeff Λ | Torus.supDisc Λ (coeffs a)^2 ≤ s^2 * Λ.card}
  have hm : MeasurableSet E := measurableSet_le
    (((Torus.measurableSup Λ).comp measurable_coeffs).pow_const 2) measurable_const
  have hh : gaussian (Coeff Λ) E ≤ ENNReal.ofReal (exp (-(Λ.card : ℝ) * exp (-(s^2)))) := by
    unfold gaussian law
    rw [withDensity_apply _ hm, ← lintegral_indicator hm]
    apply le_trans _ bound
    apply lintegral_mono
    intro a
    by_cases ha : a ∈ E
    · rw [Set.indicator_of_mem ha, densityFactor Λ hΛ a]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro i _
      have hi : ‖analysisMap Λ i a‖ ≤ s := sampleEvent hs.le a ha i
      simp only [Disk.factor, Set.indicator_of_mem (show analysisMap Λ i a ∈
        {z : ℂ | ‖z‖ ≤ s} from hi)]
      rw [analysisMap_apply]
    · rw [Set.indicator_of_notMem ha]
      exact zero_le
  simpa only [measureReal_def, E, ENNReal.toReal_ofReal (exp_pos _).le] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh)
#print axioms centeredBL
end TypicalBH.Frame
end

section

namespace TypicalBH.Frame
open MeasureTheory TypicalBH.Radial Real
open scoped ENNReal
variable {n : ℕ} (Λ : Finset (Fin n → ℕ)) [Nonempty ↥Λ]

/-- Arbitrary translations of the scalar disks on the sampling grid. -/
theorem shiftedGrid (hBL : GeometricInput Λ) {s : ℝ} (hs : 0 < s)
    (b : Grid n (gridSize Λ) → ℂ)
    (E : Set (Coeff Λ)) (hm : MeasurableSet E)
    (he : ∀ a ∈ E, ∀ z, ‖analysisMap Λ z a + b z‖ ≤ s) :
    (gaussian (Coeff Λ)).real E ≤ (1 - exp (-(s^2))) ^ Λ.card := by
  let L := gridSize Λ
  have hΛ : ∀ a : ↥Λ, ∀ i, a.val i < L := gridSizeBound
  obtain ⟨hc,hB,hI⟩ := blHypotheses hΛ
  let f := fun (i : Grid n L) (z : ℂ) => Disk.shifted s (b i) (z + b i)
  have hf (i : Grid n L) : Measurable (f i) :=
    (Disk.measurable_shifted s _).comp (measurable_id.add measurable_const)
  have h := hBL _ _ hc hB hI f hf
  have hw : ∑ _ : Grid n L, weight Λ L = (Λ.card : ℝ) := by
    simpa only [Fintype.card_coe] using totalWeight Λ L
  have hi (i : Grid n L) : (∫⁻ z, f i z) = ∫⁻ z, Disk.shifted s (b i) z :=
    lintegral_add_right_eq_self (Disk.shifted s (b i)) (b i)
  simp_rw [hi] at h
  have bound := h.trans (Disk.shifted_product hs hc hw b)
  have hh : gaussian (Coeff Λ) E ≤ ENNReal.ofReal ((1 - exp (-(s^2))) ^ Λ.card) := by
    unfold gaussian law
    rw [withDensity_apply _ hm, ← lintegral_indicator hm]
    apply le_trans _ bound
    apply lintegral_mono
    intro a
    by_cases ha : a ∈ E
    · rw [Set.indicator_of_mem ha, densityFactor Λ hΛ a]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro i _
      unfold f Disk.shifted
      rw [Set.indicator_of_mem (show analysisMap Λ i a + b i ∈ {z : ℂ | ‖z‖ ≤ s}
        from he a ha i), add_sub_cancel_right, analysisMap_apply]
    · rw [Set.indicator_of_notMem ha]
      exact zero_le
  have hp : 0 ≤ 1 - exp (-(s^2)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  simpa only [measureReal_def, ENNReal.toReal_ofReal (pow_nonneg hp _)] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh)
#print axioms shiftedGrid
end TypicalBH.Frame
end

section
namespace TypicalBH.Radial
open MeasureTheory TypicalBH.Torus Real Filter Topology
theorem theoremBReduction {d : ℕ → ℕ} (L : ∀ j, Finset (Fin (d j) → ℕ))
    [∀ j, Nonempty ↥(L j)]
    (hBL : ∀ m, Frame.GeometricInput (L m))
    (large : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      let D := ((L m).card:ℝ)^(1/(m:ℝ))
      1710 ≤ D →
      (gaussian (Coeff (L m))).real {a | ε < ratio m (coeffs a)} ≤
        4 * exp (-(D/1710 * (4:ℝ)^m))) :
    Tendsto (fun j => (L j).card) atTop atTop ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j => sphereTail (L j) j ε) atTop (𝓝 0) := by
  refine theoremBFromBounds L ?_ large
  intro ε he
  filter_upwards with m
  intro N s hn _
  have hN : 0 < N := by
    unfold N
    exact_mod_cast (show 0 < (L m).card by omega)
  have hs : 0 < s := by unfold s; positivity
  have hc := Frame.centeredBL (L m) (hBL m) (Real.sqrt_pos.mpr hs)
  rw [Real.sq_sqrt hs.le] at hc
  exact hc
#print axioms theoremBReduction
end TypicalBH.Radial
end

section

namespace TypicalBH
open Real MeasureTheory

lemma millsGrowth {L : ℝ} (hL : 1000 ≤ L) : 4 * √L ≤ exp (L/200) := by
  have he : 8/3 ≤ exp 1 := by
    have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    exact h
  have he5 : 128 ≤ exp 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8/3) he 5
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  have hsq := sq_sqrt (show 0 ≤ L by linarith)
  calc
    _ ≤ 128 * (L/200 - 5 + 1) := by nlinarith [sq_nonneg (√L - 32)]
    _ ≤ exp 5 * exp (L/200 - 5) := mul_le_mul he5 (add_one_le_exp _)
      (by linarith) (exp_pos 5).le
    _ = _ := by rw [← exp_add]; ring_nf

/-- Numerical part of (3.24), using the Mills estimate (3.19). -/
lemma millsMass {M L x q : ℝ} (hL : 1000 ≤ L) (hM : exp L ≤ M)
    (hx : x = 13 / 10 * √L)
    (hm : x / (1 + x^2) * ((√(2*π))⁻¹ * exp (-(x^2)/2)) ≤ q) :
    exp (3*L/20) ≤ M*q := by
  have hl : 0 < L := by linarith
  have hs : 0 < √L := by positivity
  have hx0 : 0 < x := hx.symm ▸ (by positivity : 0 < 13 / 10 * √L)
  have hsq : x^2 = 169*L/100 := by rw [hx, mul_pow, sq_sqrt hl.le]; ring
  have hpi : √(2*π) ≤ 3 := by
    nlinarith [sq_sqrt (by positivity : 0 ≤ 2*π), pi_le_four]
  have hfrac : 1 / (4 * √L) ≤ x / (1 + x^2) * (√(2*π))⁻¹ := by
    rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmid := mul_le_mul_of_nonneg_left hpi (show 0 ≤ 1 + x^2 by positivity)
    have hxL : x * (4 * √L) = 52 * L / 10 := by
      rw [hx]; nlinarith [sq_sqrt hl.le]
    nlinarith
  calc
    _ ≤ exp (31*L/200) / (4*√L) := by
      rw [le_div_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left (millsGrowth hL) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]; ring_nf
    _ = exp L * (1 / (4*√L) * exp (-(x^2)/2)) := by
      rw [hsq, show 31*L/200 = L + -(169*L/100)/2 by ring, exp_add]
      ring
    _ ≤ M*q := by
      refine mul_le_mul hM ?_ (by positivity) ((exp_pos L).le.trans hM)
      rw [← mul_assoc] at hm
      exact (mul_le_mul_of_nonneg_right hfrac (exp_pos _).le).trans hm

theorem millsIndependentMax {M : ℕ} {L x q : ℝ} (hL : 1000 ≤ L) (hM : exp L ≤ M)
    (hx : x = 13 / 10 * √L) (hq : q ≤ 1)
    (hm : x / (1 + x^2) * ((√(2*π))⁻¹ * exp (-(x^2)/2)) ≤ q) :
    (1-q)^M ≤ exp (-exp (3*L/20)) := by
  have h : 1 - q ≤ exp (-q) := by linarith [add_one_le_exp (-q)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hq) h M).trans ?_
  rw [← exp_nat_mul, mul_neg, exp_le_exp, neg_le_neg_iff]
  exact millsMass hL hM hx hm

lemma commonNoiseCut {L δ h z y : ℝ} (hL : 1000 ≤ L)
    (hd : 0 < δ) (hd' : δ ≤ 1/1024) (hh : h ≤ 127/100 * √L)
    (hz : -(√L / (40 * √δ)) ≤ z) (hy : 13/10 * √L < y) :
    h < √δ*z + √(1-δ)*y := by
  have hl : 0 < L := by linarith
  have hs : 0 < √L := by positivity
  have ha : 1023/1024 ≤ √(1-δ) := by
    have hh := sq_sqrt (show 0 ≤ 1-δ by linarith)
    nlinarith [sqrt_nonneg (1-δ)]
  have hb : -√L/40 ≤ √δ*z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (sqrt_nonneg _))
    have sd : 0 < √δ := by positivity
    apply le_of_eq
    field_simp
  have hc := mul_le_mul ha hy.le (by positivity) (sqrt_nonneg _)
  linarith

/-- Reduction of Lemma 3.6 to the Slepian comparison, the one-dimensional
Chernoff and Mills bounds, and the independent product formula. -/
theorem lemma36Reduction {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℕ} (Z₀ : Ω → ℝ) (Z : Fin M → Ω → ℝ)
    {L δ h p q : ℝ} (hL : 1000 ≤ L) (hM : exp L ≤ M)
    (hd : 0 < δ) (hd' : δ ≤ 1/1024) (hh : h ≤ 127/100 * √L)
    (hcomp : p ≤ μ.real {w | ∀ i, √δ * Z₀ w + √(1-δ) * Z i w ≤ h})
    (hch : ∀ t : ℝ, 0 < t → μ.real {w | Z₀ w ≤ -t} ≤ exp (-(t^2)/2))
    (hq : q ≤ 1)
    (hprod : μ.real {w | ∀ i, Z i w ≤ 13/10 * √L} = (1-q)^M)
    (hm : let x := 13/10 * √L
          x / (1 + x^2) * ((√(2*π))⁻¹ * exp (-(x^2)/2)) ≤ q) :
    p ≤ exp (-(L / (3200*δ))) + exp (-exp (3*L/20)) := by
  have hl : 0 < L := by linarith
  let t := √L / (40 * √δ)
  have ht : 0 < t := by unfold t; positivity
  have ht' : -(t^2)/2 = -(L/(3200*δ)) := by
    unfold t
    rw [div_pow, mul_pow, sq_sqrt hl.le, sq_sqrt hd.le]
    ring
  have h0 := hch t ht
  rw [ht'] at h0
  have sub : {w | ∀ i, √δ * Z₀ w + √(1-δ) * Z i w ≤ h} ⊆
      {w | Z₀ w ≤ -t} ∪ {w | ∀ i, Z i w ≤ 13/10 * √L} := by
    intro w hw
    by_cases hb : Z₀ w ≤ -t
    · exact Or.inl hb
    refine Or.inr (show ∀ i, Z i w ≤ 13/10 * √L from ?_)
    intro i
    exact le_of_not_gt fun hi => not_lt_of_ge (hw i)
      (commonNoiseCut hL hd hd' hh (le_of_not_ge hb) hi)
  refine hcomp.trans ((measureReal_mono sub).trans
    ((measureReal_union_le _ _).trans (add_le_add h0 ?_)))
  rw [hprod]
  exact millsIndependentMax hL hM rfl hq hm

#print axioms millsGrowth
#print axioms millsMass
#print axioms millsIndependentMax
#print axioms commonNoiseCut
#print axioms lemma36Reduction
end TypicalBH
end

