/- Lemma 2.3, independent uniform signs on finite product probability spaces. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

open scoped BigOperators InnerProductSpace
open Finset
namespace QuditLemma23
noncomputable section
open Classical
set_option maxHeartbeats 1000000

def sgn (b : Bool) : ℝ := if b then 1 else -1
@[simp] theorem sgn_true : sgn true = 1 := rfl
@[simp] theorem sgn_false : sgn false = -1 := rfl

theorem expect_prod {I J : Type*} [Fintype I] [Fintype J] (f : I × J → ℝ) :
    (𝔼 x, f x) = 𝔼 i, 𝔼 j, f (i,j) := by
  simpa only [Finset.univ_product_univ] using
    Finset.expect_product (Finset.univ : Finset I) (Finset.univ : Finset J) f

theorem expect_bool (f : Bool → ℝ) :
    (𝔼 b, f b) = (f true + f false)/2 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  norm_num

section One
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def oneSum {I : Type*} [Fintype I] (z : I → E) (e : I → Bool) : E :=
  ∑ i, sgn (e i) • z i

theorem pair_second (x y:E) :
    (𝔼 b : Bool, ‖sgn b • x + y‖^2) = ‖x‖^2 + ‖y‖^2 := by
  rw [expect_bool,sgn_true,sgn_false,one_smul,neg_one_smul]
  rw [show -x+y = y-x by abel,add_comm x y,norm_add_sq_real,norm_sub_sq_real]
  ring

theorem pair_fourth (x y:E) :
    (𝔼 b : Bool, ‖sgn b • x + y‖^4) ≤ ‖x‖^4 + 6*‖x‖^2*‖y‖^2 + ‖y‖^4 := by
  rw [expect_bool,sgn_true,sgn_false,one_smul,neg_one_smul]
  rw [show -x+y = y-x by abel,add_comm x y]
  have h := abs_real_inner_le_norm y x
  have hsq : ⟪y,x⟫_ℝ^2 ≤ ‖y‖^2*‖x‖^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [show ‖y+x‖^4=(‖y+x‖^2)^2 by ring,
      show ‖y-x‖^4=(‖y-x‖^2)^2 by ring,norm_add_sq_real,norm_sub_sq_real]
  nlinarith

def OneMoment (I : Type*) [Fintype I] (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ z : I → E,
    (𝔼 e : I→Bool, ‖oneSum z e‖^2) = ∑ i, ‖z i‖^2 ∧
    (𝔼 e : I→Bool, ‖oneSum z e‖^4) ≤ 3*(∑ i, ‖z i‖^2)^2

theorem one_equiv {I J : Type*} [Fintype I] [Fintype J] (p : I ≃ J)
    (h : OneMoment I E) : OneMoment J E := by
  intro z
  let q : (I→Bool) ≃ (J→Bool) := Equiv.arrowCongr p (Equiv.refl Bool)
  have hz : ∀ e : I→Bool, oneSum (z ∘ p) e = oneSum z (q e) := by
    intro e
    unfold oneSum
    apply Fintype.sum_equiv p
    intro i
    simp [q,Equiv.arrowCongr]
  have h2 : (𝔼 e : I→Bool,‖oneSum (z ∘ p) e‖^2) =
      (𝔼 e : J→Bool,‖oneSum z e‖^2) :=
    Fintype.expect_equiv q _ _ (fun e => by rw [hz])
  have h4 : (𝔼 e : I→Bool,‖oneSum (z ∘ p) e‖^4) =
      (𝔼 e : J→Bool,‖oneSum z e‖^4) :=
    Fintype.expect_equiv q _ _ (fun e => by rw [hz])
  have hsum : ∑ i, ‖(z ∘ p) i‖^2 = ∑ i, ‖z i‖^2 :=
    Fintype.sum_equiv p _ _ (fun i => rfl)
  obtain ⟨ha,hb⟩ := h (z ∘ p)
  rw [h2,hsum] at ha
  rw [h4,hsum] at hb
  exact ⟨ha,hb⟩

theorem one_empty : OneMoment PEmpty E := by
  intro z
  simp [oneSum]

theorem one_option {I : Type*} [Fintype I] (h : OneMoment I E) : OneMoment (Option I) E := by
  letI : DecidableEq (Option I) := fun a b => Classical.propDecidable (a=b)
  intro z
  let w : I→E := fun i => z (some i)
  let q : (Option I→Bool) ≃ Bool × (I→Bool) := Equiv.piOptionEquivProd
  have hz (e : Option I → Bool) :
      oneSum z e = sgn (q e).1 • z none + oneSum w (q e).2 := by
    rw [oneSum,Fintype.sum_option]
    rfl
  have hmoment (n:ℕ) : (𝔼 e : Option I→Bool,‖oneSum z e‖^n) =
      (𝔼 d : I→Bool, 𝔼 b : Bool, ‖sgn b • z none+oneSum w d‖^n) := by
    rw [Fintype.expect_equiv q _ (fun p => ‖sgn p.1 • z none + oneSum w p.2‖^n)
      (fun e => by rw [hz]),expect_prod,Finset.expect_comm]
  obtain ⟨h2,h4⟩ := h w
  constructor
  · refine (hmoment 2).trans ?_
    simp_rw [pair_second,Finset.expect_add_distrib,Fintype.expect_const,h2,Fintype.sum_option]
    rfl
  · refine (hmoment 4).le.trans ?_
    calc
      (𝔼 d : I→Bool, 𝔼 b : Bool, ‖sgn b • z none+oneSum w d‖^4) ≤
          (𝔼 d : I→Bool, (‖z none‖^4 + 6*‖z none‖^2*‖oneSum w d‖^2 + ‖oneSum w d‖^4)) :=
        Finset.expect_le_expect (fun d _ => pair_fourth _ _)
      _ ≤ 3*(∑ i, ‖z i‖^2)^2 := by
        simp_rw [Finset.expect_add_distrib,← Finset.mul_expect,Fintype.expect_const,h2,Fintype.sum_option]
        change ‖z none‖^4 + 6*‖z none‖^2*(∑ i,‖w i‖^2) +
          (𝔼 d : I→Bool, ‖oneSum w d‖^4) ≤ 3*(‖z none‖^2 + ∑ i,‖w i‖^2)^2
        nlinarith [h4, sq_nonneg (‖z none‖^2)]

theorem one_moment (I : Type*) [Fintype I] : OneMoment I E := by
  apply Fintype.induction_empty_option (P:=fun I _ => OneMoment I E)
  · intro α β inst p hp
    letI : Fintype α := Fintype.ofEquiv β p.symm
    exact one_equiv p hp
  · exact one_empty
  · intro α inst h
    exact one_option h

end One

section Interpolation
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- L1 lower bound by two applications of Cauchy--Schwarz. -/
theorem lower_of_moments (f : Ω→ℝ) (hf : ∀ x,0≤f x) (M C : ℝ)
    (hM : 0≤M) (hC : 0<C)
    (h2 : (𝔼 x, (f x)^2) = M^2)
    (h4 : (𝔼 x, (f x)^4) ≤ C*M^4) :
    M / Real.sqrt C ≤ 𝔼 x, f x := by
  let a := 𝔼 x, f x
  let c := 𝔼 x, f x^3
  let d := 𝔼 x, f x^4
  have ha : 0≤a := Finset.expect_nonneg (fun x _ => hf x)
  have hc : 0≤c := Finset.expect_nonneg (fun x _ => pow_nonneg (hf x) _)
  have hd : 0≤d := by dsimp [d]; positivity
  have hs1 := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun x => Real.sqrt (f x)) (fun x => Real.sqrt (f x)*f x)
  have eq1 (x:Ω) : Real.sqrt (f x)*(Real.sqrt (f x)*f x) = f x^2 := by
    rw [← mul_assoc,Real.mul_self_sqrt (hf x),pow_two]
  have eq2 (x:Ω) : (Real.sqrt (f x)*f x)^2 = f x^3 := by
    rw [mul_pow,Real.sq_sqrt (hf x)]
    ring
  simp_rw [eq1,Real.sq_sqrt (hf _),eq2,h2] at hs1
  change (M^2)^2 ≤ a*c at hs1
  have hs2 := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    f (fun x => f x^2)
  have eq3 (x:Ω) : f x*f x^2 = f x^3 := by ring
  have eq4 (x:Ω) : (f x^2)^2 = f x^4 := by ring
  simp_rw [eq3,eq4,h2] at hs2
  change c^2 ≤ M^2*d at hs2
  by_cases hzero : M=0
  · simpa [hzero] using ha
  have hMp : 0<M := lt_of_le_of_ne hM (Ne.symm hzero)
  have hsq := pow_le_pow_left₀ (by positivity : 0≤(M^2)^2) hs1 2
  have hh : M^8 ≤ a^2*(M^2*(C*M^4)) := by
    calc
      M^8 = ((M^2)^2)^2 := by ring
      _ ≤ (a*c)^2 := hsq
      _ = a^2*c^2 := by ring
      _ ≤ a^2*(M^2*d) := mul_le_mul_of_nonneg_left hs2 (sq_nonneg a)
      _ ≤ a^2*(M^2*(C*M^4)) := by gcongr
  have hh' : M^2 ≤ a^2*C := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<M^6)
    nlinarith only [hh]
  have hC' : 0<Real.sqrt C := Real.sqrt_pos.2 hC
  have hh'' : M^2 ≤ (a*Real.sqrt C)^2 := by
    rw [mul_pow,Real.sq_sqrt hC.le]
    exact hh'
  apply (div_le_iff₀ hC').mpr
  exact (sq_le_sq₀ hM (by positivity)).mp hh''

end Interpolation

section Two
variable {I J E : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def tuple (z : I → E) : PiLp 2 (fun _ : I => E) := (WithLp.equiv 2 _).symm z

@[simp] theorem tuple_apply (z : I→E) (i:I) : tuple z i = z i := rfl

theorem tuple_oneSum (z:I→J→E) (d:J→Bool) :
    oneSum (fun j => tuple (fun i => z i j)) d = tuple (fun i => oneSum (z i) d) := by
  ext i
  unfold oneSum
  change (∑ j, sgn (d j) • tuple (fun i => z i j)) i = ∑ j, sgn (d j) • z i j
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,PiLp.add_apply,Finset.sum_insert hj,ih,PiLp.smul_apply,tuple_apply]

def twoSum (z:I→J→E) (e:I→Bool) (d:J→Bool) : E :=
  ∑ i, ∑ j, (sgn (e i)*sgn (d j)) • z i j

theorem twoSum_eq (z:I→J→E) (e:I→Bool) (d:J→Bool) :
    twoSum z e d = oneSum (fun i => oneSum (z i) d) e := by
  simp only [twoSum,oneSum,Finset.smul_sum,mul_smul]

theorem twoFamily_moments (z:I→J→E) :
    (𝔼 e:I→Bool,𝔼 d:J→Bool,‖twoSum z e d‖^2) = (∑ i,∑ j,‖z i j‖^2) ∧
    (𝔼 e:I→Bool,𝔼 d:J→Bool,‖twoSum z e d‖^4) ≤
      9*(∑ i,∑ j,‖z i j‖^2)^2 := by
  let t := fun j : J => tuple (fun i : I => z i j)
  have ht (d : J→Bool) : ‖oneSum t d‖^2 = ∑ i, ‖oneSum (z i) d‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [t,tuple_oneSum,tuple_apply]
  have ht2 : ∑ j, ‖t j‖^2 = ∑ i,∑ j,‖z i j‖^2 := by
    simp only [t,PiLp.norm_sq_eq_of_L2,tuple_apply]
    rw [Finset.sum_comm]
  obtain ⟨h2,h4⟩ := one_moment (E:=PiLp 2 (fun _ : I => E)) J t
  constructor
  · rw [Finset.expect_comm]
    simp_rw [twoSum_eq,(one_moment I _).1,← ht,h2,ht2]
  · rw [Finset.expect_comm]
    calc
      (𝔼 d:J→Bool, 𝔼 e:I→Bool, ‖twoSum z e d‖^4) ≤
          (𝔼 d:J→Bool, 3*(∑ i,‖oneSum (z i) d‖^2)^2) := by
        apply Finset.expect_le_expect
        intro d hd
        simpa only [twoSum_eq] using (one_moment (E:=E) I (fun i => oneSum (z i) d)).2
      _ ≤ 9*(∑ i,∑ j,‖z i j‖^2)^2 := by
        simp_rw [← ht,← Finset.mul_expect]
        have he (d:J→Bool) : (‖oneSum t d‖^2)^2 = ‖oneSum t d‖^4 := by ring
        simp_rw [he]
        rw [← ht2]
        linarith

theorem twoFamily_lower (z:I→J→E) :
    Real.sqrt (∑ i,∑ j,‖z i j‖^2)/3 ≤
      (𝔼 e:I→Bool,𝔼 d:J→Bool,‖∑ i,∑ j,(sgn (e i)*sgn (d j)) • z i j‖) := by
  obtain ⟨h2,h4⟩ := twoFamily_moments z
  let M := Real.sqrt (∑ i,∑ j,‖z i j‖^2)
  have hM : M^2 = ∑ i,∑ j,‖z i j‖^2 := Real.sq_sqrt (by positivity)
  have hM4 : M^4 = (∑ i,∑ j,‖z i j‖^2)^2 := by rw [show M^4=(M^2)^2 by ring,hM]
  have h := lower_of_moments (fun p : (I→Bool) × (J→Bool) => ‖twoSum z p.1 p.2‖)
    (fun _ => norm_nonneg _) M 9 (by positivity) (by norm_num)
    (by rw [expect_prod,hM]; exact h2)
    (by rw [expect_prod,hM4]; exact h4)
  rw [expect_prod,show Real.sqrt 9=3 by
    have hh := Real.sqrt_mul_self (by norm_num : (0:ℝ)≤3)
    norm_num at hh ⊢
    ] at h
  exact h

end Two

section Complex
variable {I J E : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem twoFamily_lower_complex (z:I→J→E) :
    Real.sqrt (∑ i,∑ j,‖z i j‖^2)/3 ≤
      (𝔼 e:I→Bool,𝔼 d:J→Bool,‖∑ i,∑ j,(sgn (e i)*sgn (d j)) • z i j‖) := by
  letI := InnerProductSpace.complexToReal (G:=E)
  exact twoFamily_lower z
end Complex

#print axioms one_moment
#print axioms lower_of_moments
#print axioms twoFamily_lower
#print axioms twoFamily_lower_complex

end
end QuditLemma23
