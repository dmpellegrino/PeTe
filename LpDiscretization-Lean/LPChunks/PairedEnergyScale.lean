import LPChunks.PairedLocalizedEnergy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace PTPaired
open Finset

/-- Convert the Lipschitz estimate of a height band into the
quadratic energy at the original p-moment scale. -/
theorem paired_scaled_energy_scalar (p t tau lip C E : ℝ)
    (ht : 0 < t) (htau : 0 ≤ tau) (hlip : 0 ≤ lip)
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hLip : lip ≤ C*t^(p-1)) :
    E/(t/4)^p*(3*lip*tau*t)^2 ≤
      9*C^2*(4:ℝ)^p*E*tau^2*(t^(p/2))^2 := by
  have ht1 : t^(p-1)*t = t^p := by
    calc
      _ = t^(p-1)*t^(1:ℝ) := by rw [Real.rpow_one]
      _ = t^p := by rw [← Real.rpow_add ht]; congr 1; ring
  have hp2 : (t^(p/2))^2 = t^p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1; norm_num
  have hA : 0 ≤ 3*lip*tau*t := by positivity
  have hB : 0 ≤ 3*C*tau*t^p := by positivity
  have hAB : 3*lip*tau*t ≤ 3*C*tau*t^p := by
    calc
      _ = (3*tau*t)*lip := by ring
      _ ≤ (3*tau*t)*(C*t^(p-1)) :=
        mul_le_mul_of_nonneg_left hLip (by positivity)
      _ = 3*C*tau*(t^(p-1)*t) := by ring
      _ = _ := by rw [ht1]
  have hsq : (3*lip*tau*t)^2 ≤ (3*C*tau*t^p)^2 := by
    exact pow_le_pow_left₀ hA hAB 2
  have htP : 0 < t^p := Real.rpow_pos_of_pos ht _
  have h4P : 0 < (4:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  calc
    _ ≤ E/(t/4)^p*(3*C*tau*t^p)^2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by
      rw [hp2,Real.div_rpow ht.le (by norm_num) p]
      field_simp [htP.ne',h4P.ne']; ring

/-- The scale cancellation inside the Cauchy--Schwarz bound.
The entropy contains two inverse mesh powers; the paired energy
contains two powers of the relative mesh and p powers of the height. -/
theorem paired_entropy_energy_scalar
    (S E K B H F tau t a p : ℝ)
    (_hS0 : 0 ≤ S) (hE0 : 0 ≤ E) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (hF : 0 ≤ F) (htau : 0 < tau) (ht : 0 < t)
    (hS : S ≤ K*H*(tau^(-1-a))^2*(t^(-1-a))^2)
    (hE : E ≤ B*F*tau^2*(t^(p/2))^2) :
    Real.sqrt (32*S*E) ≤
      Real.sqrt (32*K*B*H)*tau^(-a)*t^(p/2-1-a)*Real.sqrt F := by
  have hτ : tau^(-1-a)*tau = tau^(-a) := by
    calc
      _ = tau^(-1-a)*tau^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add htau]; congr 1; ring
  have ht' : t^(-1-a)*t^(p/2) = t^(p/2-1-a) := by
    rw [← Real.rpow_add ht]
    congr 1; ring
  have hC : 0 ≤ 32*K*B*H := by positivity
  have hb : 0 ≤ Real.sqrt (32*K*B*H)*tau^(-a)*t^(p/2-1-a)*Real.sqrt F :=
    by positivity
  have hp : 32*S*E ≤
      (Real.sqrt (32*K*B*H)*tau^(-a)*t^(p/2-1-a)*Real.sqrt F)^2 := by
    calc
      _ = 32*(S*E) := by ring
      _ ≤ 32*((K*H*(tau^(-1-a))^2*(t^(-1-a))^2)*
        (B*F*tau^2*(t^(p/2))^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hS hE hE0 (by positivity)) (by norm_num)
      _ = (32*K*B*H)*F*(tau^(-1-a)*tau)^2*(t^(-1-a)*t^(p/2))^2 := by ring
      _ = _ := by
        rw [hτ,ht']
        simp only [mul_pow,Real.sq_sqrt hC,Real.sq_sqrt hF]
        ring
  have h := Real.sqrt_le_sqrt hp
  rwa [Real.sqrt_sq hb] at h

/-- Convert the scalar entropy majorant u^{-2}(u^{-a})^2
to the exact squared inverse-mesh factor for a paired band. -/
theorem paired_inverse_mesh_scalar (c tau t a : ℝ)
    (hc : 0 < c) (htau : 0 < tau) (ht : 0 < t) :
    (c*tau*t)^(-2:ℝ)*((c*tau*t)^(-a))^2 =
      (c^(-1-a))^2*(tau^(-1-a))^2*(t^(-1-a))^2 := by
  have hf (x : ℝ) (hx : 0 < x) :
      x^(-2:ℝ)*(x^(-a))^2 = (x^(-1-a))^2 := by
    rw [← Real.rpow_natCast (x^(-a)) 2,
      ← Real.rpow_mul hx.le, ← Real.rpow_add hx,
      ← Real.rpow_natCast (x^(-1-a)) 2, ← Real.rpow_mul hx.le]
    congr 1
    push_cast
    ring
  rw [hf _ (by positivity),Real.mul_rpow (by positivity) ht.le,
    Real.mul_rpow hc.le htau.le]
  ring

#print axioms paired_scaled_energy_scalar
#print axioms paired_entropy_energy_scalar
#print axioms paired_inverse_mesh_scalar



/-- The localized energy bound at the actual consecutive mesh, with
the Lipschitz constant at the height scale. -/
theorem paired_scaled_localized_energy {C I : Type*}
    [DecidableEq C] [Fintype I] [DecidableEq I]
    (A : Finset C) (b : C → I → ℝ) (z x y : I → ℝ)
    (f : ℝ → ℝ) (p t tau lip K : ℝ)
    (hp : 0 < p) (ht : 0 < t) (htau : 0 ≤ tau)
    (hlip : 0 ≤ lip) (hK : 0 ≤ K)
    (hsmall : 2*tau*t ≤ t/4)
    (hx : ∀ i, |x i-z i| ≤ tau*t)
    (hy : ∀ i, |y i-z i| ≤ 2*tau*t)
    (hf : ∀ r, f r ≠ 0 → t/2 ≤ |r| ∧ |r| ≤ 2*t)
    (hLip : ∀ a c, |f a-f c| ≤ lip*|a-c|)
    (hlipK : lip ≤ K*t^(p-1))
    (hd : ∀ r ∈ A, ∀ s ∈ A, ∀ i, b r i ≠ 0 → b s i ≠ 0 → r = s)
    (hg : ∀ i, (∑ r ∈ A, b r i) = f (x i)-f (y i)) :
    let F := ∑ i ∈ univ.filter (fun i => t/4 ≤ |z i| ∧ |z i| ≤ 3*t), |z i|^p
    (∑ r ∈ A, ∑ i, (b r i)^2) ≤
      9*K^2*(4:ℝ)^p*F*tau^2*(t^(p/2))^2 := by
  classical
  intro F
  have hF : 0 ≤ F := sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  exact (paired_localized_height_energy A b z x y f p t tau lip
    hp ht htau hlip hsmall hx hy hf hLip hd hg).trans
    (paired_scaled_energy_scalar p t tau lip K F ht htau hlip hK hF hlipK)

#print axioms paired_scaled_localized_energy


/-- Section 5, (5.2), initial resolution: the band amplitude is
at most (2*t)^p. The factor 256^2 accounts for tau_0 = 1/256. -/
theorem initial_scaled_localized_energy {C I : Type*}
    [DecidableEq C] [Fintype I] [DecidableEq I]
    (A : Finset C) (b : C → I → ℝ) (z x : I → ℝ)
    (f : ℝ → ℝ) (p t : ℝ)
    (hp : 0 < p) (ht : 0 < t)
    (hx : ∀ i, |x i-z i| ≤ t/4)
    (hf : ∀ r, f r ≠ 0 → t/2 ≤ |r| ∧ |r| ≤ 2*t)
    (hbound : ∀ r, |f r| ≤ (2*t)^p)
    (hd : ∀ r ∈ A, ∀ s ∈ A, ∀ i, b r i ≠ 0 → b s i ≠ 0 → r = s)
    (hg : ∀ i, (∑ r ∈ A, b r i) = f (x i)) :
    let F := ∑ i ∈ univ.filter (fun i => t/4 ≤ |z i| ∧ |z i| ≤ 3*t), |z i|^p
    (∑ r ∈ A, ∑ i, (b r i)^2) ≤
      (256:ℝ)^2*(4:ℝ)^p*((2:ℝ)^p)^2*F*(1/256:ℝ)^2*(t^(p/2))^2 := by
  classical
  intro F
  have hp2 : (t^(p/2))^2 = t^p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1; norm_num
  have htP : 0 < t^p := Real.rpow_pos_of_pos ht _
  have h4P : 0 < (4:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  calc
    _ ≤ F/(t/4)^p*((2*t)^p)^2 :=
      initial_localized_height_energy A b z x f p t ((2*t)^p)
        hp ht (by positivity) hx hf hbound hd hg
    _ = _ := by
      rw [hp2, Real.div_rpow ht.le (by norm_num) p,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le]
      field_simp [htP.ne',h4P.ne']; ring

#print axioms initial_scaled_localized_energy


/-- Section 5: aggregate the realized record constraints with their
actual layer multiplicities. This is the finite-family part of (5.4);
the rooted dictionary estimate supplies the entropy bound separately. -/
theorem paired_realized_profile_discrepancy {C I J : Type*}
    [DecidableEq C] [Fintype I] [Fintype J]
    (A : Finset C) (b : C → I → ℝ) (chi : I → ℝ)
    (nu : C → J → ℕ) (N : J → ℕ) (L : J → ℝ)
    (lam : C → ℝ) (E : ℝ)
    (hL : ∀ j, 0 ≤ L j)
    (hN : ∀ j, (∑ r ∈ A, nu r j) ≤ N j)
    (hlam : ∀ r ∈ A, 0 ≤ lam r)
    (hcost : ∀ r ∈ A, (lam r)^2 ≤ 32*∑ j, (nu r j : ℝ)*L j)
    (hE : (∑ r ∈ A, ∑ i, (b r i)^2) ≤ E)
    (hchi : ∀ r ∈ A, |∑ i, chi i*b r i| ≤
      lam r*Real.sqrt (∑ i, (b r i)^2)) :
    |∑ i, chi i*(∑ r ∈ A, b r i)| ≤
      Real.sqrt ((32*∑ j, (N j : ℝ)*L j)*E) := by
  classical
  let d := fun r => ∑ i, chi i*b r i
  let m := fun r => Real.sqrt (∑ i, (b r i)^2)
  have hswap : (∑ i, chi i*(∑ r ∈ A, b r i)) = ∑ r ∈ A, d r := by
    simp only [mul_sum,d]
    exact sum_comm
  have hsq (r : C) : (m r)^2 = ∑ i, (b r i)^2 :=
    Real.sq_sqrt (sum_nonneg (fun i _ => sq_nonneg (b r i)))
  have hm : (∑ r ∈ A, (m r)^2) ≤ E := by
    simpa only [hsq] using hE
  have hbudget : (∑ r ∈ A, (lam r)^2) ≤ 32*∑ j, (N j : ℝ)*L j := by
    calc
      _ ≤ ∑ r ∈ A, 32*∑ j, (nu r j : ℝ)*L j := sum_le_sum hcost
      _ = 32*∑ j, (∑ r ∈ A, (nu r j : ℝ))*L j := by
        rw [← mul_sum, sum_comm]
        simp only [sum_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum
        intro j _
        have hn : (∑ r ∈ A, (nu r j : ℝ)) ≤ (N j : ℝ) := by
          exact_mod_cast hN j
        exact mul_le_mul_of_nonneg_right hn (hL j)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := A) (f := lam) (g := m)
  have hB : 0 ≤ 32*∑ j, (N j : ℝ)*L j :=
    (sum_nonneg (fun r (_ : r ∈ A) => sq_nonneg (lam r))).trans hbudget
  have hnon : 0 ≤ ∑ r ∈ A, lam r*m r :=
    sum_nonneg (fun r hr => mul_nonneg (hlam r hr) (Real.sqrt_nonneg _))
  have hprod : (∑ r ∈ A, lam r*m r)^2 ≤ (32*∑ j, (N j : ℝ)*L j)*E :=
    hcs.trans ((mul_le_mul_of_nonneg_right hbudget
      (sum_nonneg (fun r _ => sq_nonneg (m r)))).trans
      (mul_le_mul_of_nonneg_left hm hB))
  rw [hswap]
  calc
    _ ≤ ∑ r ∈ A, |d r| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le A d
    _ ≤ ∑ r ∈ A, lam r*m r := sum_le_sum hchi
    _ ≤ _ := by
      have h := Real.sqrt_le_sqrt hprod
      rwa [Real.sqrt_sq hnon] at h

/-- Insert the normalized entropy and energy estimates into the
actual record sum, using the same coloring for all records. -/
theorem paired_realized_scaled_discrepancy {C I J : Type*}
    [DecidableEq C] [Fintype I] [Fintype J]
    (A : Finset C) (b : C → I → ℝ) (chi g : I → ℝ)
    (nu : C → J → ℕ) (N : J → ℕ) (L : J → ℝ)
    (lam : C → ℝ) (K B H F tau t a p : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hH : 0 ≤ H) (hF : 0 ≤ F)
    (htau : 0 < tau) (ht : 0 < t)
    (hL : ∀ j, 0 ≤ L j)
    (hN : ∀ j, (∑ r ∈ A, nu r j) ≤ N j)
    (hlam : ∀ r ∈ A, 0 ≤ lam r)
    (hcost : ∀ r ∈ A, (lam r)^2 ≤ 32*∑ j, (nu r j : ℝ)*L j)
    (hchi : ∀ r ∈ A, |∑ i, chi i*b r i| ≤
      lam r*Real.sqrt (∑ i, (b r i)^2))
    (hg : ∀ i, (∑ r ∈ A, b r i) = g i)
    (hS : (∑ j, (N j : ℝ)*L j) ≤
      K*H*(tau^(-1-a))^2*(t^(-1-a))^2)
    (hE : (∑ r ∈ A, ∑ i, (b r i)^2) ≤ B*F*tau^2*(t^(p/2))^2) :
    |∑ i, chi i*g i| ≤
      Real.sqrt (32*K*B*H)*tau^(-a)*t^(p/2-1-a)*Real.sqrt F := by
  let S := ∑ j, (N j : ℝ)*L j
  let E := ∑ r ∈ A, ∑ i, (b r i)^2
  have hs0 : 0 ≤ S := sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hL j))
  have he0 : 0 ≤ E := sum_nonneg (fun r _ => sum_nonneg (fun i _ => sq_nonneg (b r i)))
  have hd := paired_realized_profile_discrepancy A b chi nu N L lam E
    hL hN hlam hcost le_rfl hchi
  simp only [hg] at hd
  exact hd.trans (paired_entropy_energy_scalar S E K B H F tau t a p
    hs0 he0 hK hB hH hF htau ht hS hE)

#print axioms paired_realized_profile_discrepancy
#print axioms paired_realized_scaled_discrepancy


/-- The mesh logarithm in the common address and alphabet charges
of Section 5 is bounded by the inverse mesh power. -/
theorem paired_mesh_log_absorption (a u : ℝ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1) :
    Real.log (2/u) ≤ (Real.log 2+1/a)*u^(-a) := by
  have hX : 1 ≤ u^(-a) := (Real.rpow_zero u).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge hu hu1 (neg_nonpos.mpr ha.le))
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (-a))
  rw [Real.log_rpow hu] at hlog
  have hneg : -Real.log u ≤ u^(-a)/a := by
    apply (le_div_iff₀ ha).2
    linarith only [hlog]
  have h2 : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  calc
    _ = Real.log 2-Real.log u := Real.log_div (by norm_num) hu.ne'
    _ ≤ Real.log 2*u^(-a)+u^(-a)/a := by
      have h := mul_le_mul_of_nonneg_left hX h2
      linarith only [h,hneg]
    _ = _ := by ring

/-- Entropy in Section 5 with the degree charge and the common
logarithmic charges kept separate. The latter need not be counted
at the largest degree of the deepest layer. The length bounds
are those for the combined lists, including their rounding factor A. -/
theorem paired_layer_entropy_from_separate_charges
    (n : ℕ) (N : Fin n → ℕ) (L : Fin n → ℝ)
    (a u A C H : ℝ) (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hH : 1 ≤ H)
    (hN : ∀ j, (N j:ℝ) ≤ A*(1/u^2)/(u^(-a))^(2*j.val))
    (hL0 : ∀ j, 0 ≤ L j)
    (hL : ∀ j, L j ≤ C*((u^(-a))^(j.val+1)*(H+u^(-a))+
      H+Real.log (2/u))) :
    (∑ j, (N j:ℝ)*L j) ≤
      2*(n:ℝ)*A*C*(2+Real.log 2+1/a)*(1/u^2)*(u^(-a))^2*H := by
  let X := u^(-a)
  let U := 1/u^2
  let D := Real.log (2:ℝ)+1/a
  have hX : 1 ≤ X := (Real.rpow_zero u).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge hu hu1 (neg_nonpos.mpr ha.le))
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hU : 0 ≤ U := by unfold U; positivity
  have hD : 0 ≤ D := add_nonneg (Real.log_nonneg (by norm_num))
    (div_nonneg zero_le_one ha.le)
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hlog : Real.log (2/u) ≤ D*X := paired_mesh_log_absorption a u ha hu hu1
  have hHX : H+X ≤ 2*X*H := by
    have h1 : H ≤ X*H := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hX hH0
    have h2 : X ≤ X*H := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hH hX0.le
    linarith only [h1,h2]
  have hcommon : H+Real.log (2/u) ≤ (1+D)*(H+X) := by
    calc
      _ ≤ H+D*X := add_le_add_left hlog H
      _ ≤ H+X+D*H+D*X := by
        have hDH := mul_nonneg hD hH0
        linarith only [hDH,hX0.le]
      _ = _ := by ring
  have hweight (j : Fin n) : L j ≤ C*(2+D)*X^(j.val+1)*(H+X) := by
    have hpow : 1 ≤ X^(j.val+1) := one_le_pow₀ hX
    have hprod : H+X ≤ X^(j.val+1)*(H+X) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hpow (add_nonneg hH0 hX0.le)
    have hcommon' : H+Real.log (2/u) ≤ (1+D)*(X^(j.val+1)*(H+X)) :=
      hcommon.trans (mul_le_mul_of_nonneg_left hprod (by linarith only [hD]))
    calc
      _ ≤ C*(X^(j.val+1)*(H+X)+H+Real.log (2/u)) := hL j
      _ ≤ C*(X^(j.val+1)*(H+X)+(1+D)*(X^(j.val+1)*(H+X))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hcommon']) hC
      _ = _ := by ring
  have hratio (j : ℕ) : X^(j+1)/X^(2*j) ≤ X := by
    apply (div_le_iff₀ (pow_pos hX0 _)).2
    rw [pow_succ, mul_comm X (X^(2*j))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX (by omega)) hX0.le
  have hterm (j : Fin n) : (N j:ℝ)*L j ≤ 2*A*C*(2+D)*U*X^2*H := by
    have hpos : 0 ≤ A*U/X^(2*j.val) := by positivity
    have hC' : 0 ≤ 2+D := by linarith only [hD]
    calc
      _ ≤ (A*U/X^(2*j.val))*(C*(2+D)*X^(j.val+1)*(H+X)) :=
        mul_le_mul (hN j) (hweight j) (hL0 j) hpos
      _ = A*C*(2+D)*U*(X^(j.val+1)/X^(2*j.val))*(H+X) := by ring
      _ ≤ A*C*(2+D)*U*X*(H+X) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hratio j.val) (by positivity)) (by positivity)
      _ ≤ A*C*(2+D)*U*X*(2*X*H) :=
        mul_le_mul_of_nonneg_left hHX (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ _j : Fin n, 2*A*C*(2+D)*U*X^2*H := sum_le_sum (fun j _ => hterm j)
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      dsimp [D,U,X]
      ring

#print axioms paired_mesh_log_absorption
#print axioms paired_layer_entropy_from_separate_charges

/-- Section 5: apply the layer estimate to the actual logarithmic
charge of a dictionary. P is the common product
(64*m/h)*(2+K)*(2+Q)*(2+W*(2/epsilon)^p).
Only the degree factor depends on the layer. -/
theorem paired_dictionary_entropy
    (n : ℕ) (N D : Fin n → ℕ)
    (a u A C H P : ℝ) (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hH : 1 ≤ H) (hP : 1 ≤ P)
    (hN : ∀ j, (N j:ℝ) ≤ A*(1/u^2)/(u^(-a))^(2*j.val))
    (hdegree : ∀ j, Real.log (2+(D j:ℝ)) ≤
      C*(u^(-a))^(j.val+1)*(H+u^(-a)))
    (hcommon : Real.log P ≤ C*(H+Real.log (2/u))) :
    (∑ j, (N j:ℝ)*Real.log (P*(2+(D j:ℝ)))) ≤
      2*(n:ℝ)*A*C*(2+Real.log 2+1/a)*(1/u^2)*(u^(-a))^2*H := by
  let L : Fin n → ℝ := fun j => Real.log (P*(2+(D j:ℝ)))
  have hD (j : Fin n) : 1 ≤ 2+(D j:ℝ) := by
    have h : 0 ≤ (D j:ℝ) := Nat.cast_nonneg _
    linarith only [h]
  have hL0 (j : Fin n) : 0 ≤ L j :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hP (hD j))
  have hL (j : Fin n) : L j ≤ C*((u^(-a))^(j.val+1)*(H+u^(-a))+
      H+Real.log (2/u)) := by
    change Real.log (P*(2+(D j:ℝ))) ≤ _
    rw [Real.log_mul (zero_lt_one.trans_le hP).ne' (zero_lt_one.trans_le (hD j)).ne']
    calc
      _ ≤ C*(H+Real.log (2/u))+C*(u^(-a))^(j.val+1)*(H+u^(-a)) :=
        add_le_add hcommon (hdegree j)
      _ = _ := by ring
  exact paired_layer_entropy_from_separate_charges n N L a u A C H
    ha hu hu1 hA hC hH hN hL0 hL

/-- The dictionary budget at the paired mesh, in the exact form
used by the certified discrepancy estimate. -/
theorem paired_dictionary_entropy_at_mesh
    (n : ℕ) (N D : Fin n → ℕ)
    (a c tau t A C H P : ℝ) (ha : 0 < a) (hc : 0 < c)
    (htau : 0 < tau) (ht : 0 < t) (hu1 : c*tau*t ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hH : 1 ≤ H) (hP : 1 ≤ P)
    (hN : ∀ j, (N j:ℝ) ≤ A*(1/(c*tau*t)^2)/((c*tau*t)^(-a))^(2*j.val))
    (hdegree : ∀ j, Real.log (2+(D j:ℝ)) ≤
      C*((c*tau*t)^(-a))^(j.val+1)*(H+(c*tau*t)^(-a)))
    (hcommon : Real.log P ≤ C*(H+Real.log (2/(c*tau*t)))) :
    (∑ j, (N j:ℝ)*Real.log (P*(2+(D j:ℝ)))) ≤
      (2*(n:ℝ)*A*C*(2+Real.log 2+1/a)*(c^(-1-a))^2)*
        H*(tau^(-1-a))^2*(t^(-1-a))^2 := by
  let u := c*tau*t
  have hu : 0 < u := by dsimp [u]; positivity
  have hb := paired_dictionary_entropy n N D a u A C H P ha hu hu1
    hA hC hH hP hN hdegree hcommon
  have he : 1/u^2 = u^(-2:ℝ) := by
    rw [Real.rpow_neg hu.le]
    rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast, one_div]
  have hscale : (1/u^2)*(u^(-a))^2 =
      (c^(-1-a))^2*(tau^(-1-a))^2*(t^(-1-a))^2 := by
    rw [he]
    exact paired_inverse_mesh_scalar c tau t a hc htau ht
  calc
    _ ≤ 2*(n:ℝ)*A*C*(2+Real.log 2+1/a)*(1/u^2)*(u^(-a))^2*H := hb
    _ = (2*(n:ℝ)*A*C*(2+Real.log 2+1/a))*((1/u^2)*(u^(-a))^2)*H := by ring
    _ = _ := by rw [hscale]; ring

#print axioms paired_dictionary_entropy
#print axioms paired_dictionary_entropy_at_mesh

/-- Assemble (5.3) and (5.4) without taking the entropy sum
as an assumption. The degree and common product bounds are exactly
the separate quantitative estimates for the concrete dictionaries. -/
theorem paired_dictionary_scaled_discrepancy {R I : Type*}
    [DecidableEq R] [Fintype I]
    (n : ℕ) (S : Finset R) (b : R → I → ℝ) (chi g : I → ℝ)
    (nu : R → Fin n → ℕ) (N D : Fin n → ℕ) (lam : R → ℝ)
    (a c tau t A C H P B F p : ℝ)
    (ha : 0 < a) (hc : 0 < c) (htau : 0 < tau) (ht : 0 < t)
    (hu1 : c*tau*t ≤ 1) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hH : 1 ≤ H) (hP : 1 ≤ P) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hN : ∀ j, (N j:ℝ) ≤ A*(1/(c*tau*t)^2)/((c*tau*t)^(-a))^(2*j.val))
    (hdegree : ∀ j, Real.log (2+(D j:ℝ)) ≤
      C*((c*tau*t)^(-a))^(j.val+1)*(H+(c*tau*t)^(-a)))
    (hcommon : Real.log P ≤ C*(H+Real.log (2/(c*tau*t))))
    (hprofile : ∀ j, (∑ r ∈ S, nu r j) ≤ N j)
    (hlam : ∀ r ∈ S, 0 ≤ lam r)
    (hcost : ∀ r ∈ S, (lam r)^2 ≤
      32*∑ j, (nu r j:ℝ)*Real.log (P*(2+(D j:ℝ))))
    (hchi : ∀ r ∈ S, |∑ i, chi i*b r i| ≤
      lam r*Real.sqrt (∑ i, (b r i)^2))
    (hg : ∀ i, (∑ r ∈ S, b r i) = g i)
    (hE : (∑ r ∈ S, ∑ i, (b r i)^2) ≤ B*F*tau^2*(t^(p/2))^2) :
    let K := 2*(n:ℝ)*A*C*(2+Real.log 2+1/a)*(c^(-1-a))^2
    |∑ i, chi i*g i| ≤
      Real.sqrt (32*K*B*H)*tau^(-a)*t^(p/2-1-a)*Real.sqrt F := by
  intro K
  let L : Fin n → ℝ := fun j => Real.log (P*(2+(D j:ℝ)))
  have hL (j : Fin n) : 0 ≤ L j := by
    have hD : 1 ≤ 2+(D j:ℝ) := by
      have h : 0 ≤ (D j:ℝ) := Nat.cast_nonneg _
      linarith only [h]
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hP hD)
  have hlog : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hS := paired_dictionary_entropy_at_mesh n N D a c tau t A C H P
    ha hc htau ht hu1 hA hC hH hP hN hdegree hcommon
  exact paired_realized_scaled_discrepancy S b chi g nu N L lam K B H F tau t a p
    hK hB (zero_le_one.trans hH) hF htau ht hL hprofile hlam hcost hchi hg hS hE

#print axioms paired_dictionary_scaled_discrepancy

/-- Sum the actual layer length caps; the number of stages is fixed.
The decreasing inverse degree factors can only improve this bound. -/
theorem paired_total_length_bound
    (n : ℕ) (N : Fin n → ℕ) (a u A : ℝ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1) (hA : 0 ≤ A)
    (hN : ∀ j, (N j:ℝ) ≤ A*(1/u^2)/(u^(-a))^(2*j.val)) :
    (∑ j, (N j:ℝ)) ≤ (n:ℝ)*A*(1/u^2) := by
  have hX : 1 ≤ u^(-a) := (Real.rpow_zero u).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge hu hu1 (neg_nonpos.mpr ha.le))
  have hterm (j : Fin n) : (N j:ℝ) ≤ A*(1/u^2) := by
    have hd : 1 ≤ (u^(-a))^(2*j.val) := one_le_pow₀ hX
    exact (hN j).trans (div_le_self (by positivity) hd)
  calc
    _ ≤ ∑ _j : Fin n, A*(1/u^2) := sum_le_sum (fun j _ => hterm j)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

/-- The common product from Section 4, used with the paired lists
in Section 5. V is 64*m/h and r is 2/epsilon.
The bounds V ≤ V0/u and r ≤ T/u follow from the mesh choice.
K and Q are the combined length and alphabet bounds. -/
theorem paired_common_dictionary_log
    (u K Q W V r V0 T k p : ℝ)
    (hu : 0 < u) (hu1 : u ≤ 1) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hW : 0 ≤ W) (hV : 1 ≤ V) (hr : 0 ≤ r)
    (hV0 : 1 ≤ V0) (hT : 1 ≤ T) (hk : 0 ≤ k) (hp : 0 ≤ p)
    (hKmax : K ≤ k*(1/u^2)) (hQmax : Q ≤ 2*(1+2/u^4))
    (hVmax : V ≤ V0/u) (hrmax : r ≤ T/u) :
    let P := V*(2+K)*(2+Q)*(2+W*r^p)
    let H := 1+Real.log (2+W)
    let C := 8+p+Real.log V0+Real.log (2+k)+Real.log 8+p*Real.log T
    1 ≤ P ∧ Real.log P ≤ C*(H+Real.log (2/u)) := by
  intro P H C
  let x := 1/u
  have hx : 1 ≤ x := (le_div_iff₀ hu).2 (by simpa only [one_mul] using hu1)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hx2 : 1 ≤ x^2 := one_le_pow₀ hx
  have hx4 : 1 ≤ x^4 := one_le_pow₀ hx
  have h2 : 1/u^2 = x^2 := by dsimp [x]; rw [div_pow,one_pow]
  have h4 : 1/u^4 = x^4 := by dsimp [x]; rw [div_pow,one_pow]
  have hK' : K ≤ k*x^2 := by rw [← h2]; exact hKmax
  have hQ' : Q ≤ 2+4*x^4 := by
    rw [← h4]
    calc
      _ ≤ 2*(1+2/u^4) := hQmax
      _ = _ := by ring
  have hbK : 2+K ≤ (2+k)*x^2 := by
    have h := mul_le_mul_of_nonneg_left hx2 (by norm_num : (0:ℝ) ≤ 2)
    nlinarith only [hK',h]
  have hbQ : 2+Q ≤ 8*x^4 := by
    have h := mul_le_mul_of_nonneg_left hx4 (by norm_num : (0:ℝ) ≤ 4)
    linarith only [hQ',h]
  have hbV : V ≤ V0*x := by
    calc
      _ ≤ V0/u := hVmax
      _ = _ := by dsimp [x]; ring
  have hbR : r ≤ T*x := by
    calc
      _ ≤ T/u := hrmax
      _ = _ := by dsimp [x]; ring
  have hTx : 1 ≤ T*x := one_le_mul_of_one_le_of_one_le hT hx
  have hTxP : 1 ≤ (T*x)^p := by
    calc
      (1:ℝ) = (1:ℝ)^p := (Real.one_rpow p).symm
      _ ≤ _ := Real.rpow_le_rpow zero_le_one hTx hp
  have hbW : 2+W*r^p ≤ (2+W)*(T*x)^p := by
    have hwp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr hbR hp) hW
    have htw := mul_le_mul_of_nonneg_left hTxP (by norm_num : (0:ℝ) ≤ 2)
    nlinarith only [hwp,htw]
  have hK1 : 1 ≤ 2+K := by linarith only [hK]
  have hQ1 : 1 ≤ 2+Q := by linarith only [hQ]
  have hW1 : 1 ≤ 2+W*r^p := by
    have h := mul_nonneg hW (Real.rpow_nonneg hr p)
    linarith only [h]
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hV hK1) hQ1) hW1
  have hlogV : Real.log V ≤ Real.log V0+Real.log x := by
    rw [← Real.log_mul (zero_lt_one.trans_le hV0).ne' hx0.ne']
    exact Real.log_le_log (zero_lt_one.trans_le hV) hbV
  have hlogK : Real.log (2+K) ≤ Real.log (2+k)+2*Real.log x := by
    calc
      _ ≤ Real.log ((2+k)*x^2) := Real.log_le_log (by positivity) hbK
      _ = _ := by rw [Real.log_mul (by positivity : 2+k ≠ 0) (pow_pos hx0 _).ne',Real.log_pow]; norm_num
  have hlogQ : Real.log (2+Q) ≤ Real.log 8+4*Real.log x := by
    calc
      _ ≤ Real.log (8*x^4) := Real.log_le_log (by positivity) hbQ
      _ = _ := by rw [Real.log_mul (by norm_num : (8:ℝ) ≠ 0) (pow_pos hx0 _).ne',Real.log_pow]; norm_num
  have hlogW : Real.log (2+W*r^p) ≤ Real.log (2+W)+p*(Real.log T+Real.log x) := by
    calc
      _ ≤ Real.log ((2+W)*(T*x)^p) := Real.log_le_log (by positivity) hbW
      _ = _ := by
        rw [Real.log_mul (by positivity : 2+W ≠ 0)
          (Real.rpow_pos_of_pos (zero_lt_one.trans_le hTx) p).ne',
          Real.log_rpow (zero_lt_one.trans_le hTx),
          Real.log_mul (zero_lt_one.trans_le hT).ne' hx0.ne']
  have hsum : Real.log P ≤ Real.log V0+Real.log (2+k)+Real.log 8+
      p*Real.log T+Real.log (2+W)+(7+p)*Real.log x := by
    dsimp [P]
    have hVK := mul_ne_zero (zero_lt_one.trans_le hV).ne' (zero_lt_one.trans_le hK1).ne'
    rw [Real.log_mul (mul_ne_zero hVK (zero_lt_one.trans_le hQ1).ne')
      (zero_lt_one.trans_le hW1).ne',
      Real.log_mul hVK (zero_lt_one.trans_le hQ1).ne',
      Real.log_mul (zero_lt_one.trans_le hV).ne' (zero_lt_one.trans_le hK1).ne']
    linarith only [hlogV,hlogK,hlogQ,hlogW]
  have hVlog : 0 ≤ Real.log V0 := Real.log_nonneg hV0
  have hklog : 0 ≤ Real.log (2+k) := Real.log_nonneg (by linarith only [hk])
  have h8log : 0 ≤ Real.log (8:ℝ) := Real.log_nonneg (by norm_num)
  have hTlog : 0 ≤ Real.log T := Real.log_nonneg hT
  have hWlog : 0 ≤ Real.log (2+W) := Real.log_nonneg (by linarith only [hW])
  have hpT := mul_nonneg hp hTlog
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogmesh : Real.log x ≤ Real.log (2/u) := by
    apply Real.log_le_log hx0
    dsimp [x]
    exact div_le_div_of_nonneg_right (by norm_num) hu.le
  have hH : 1 ≤ H := by dsimp [H]; linarith only [hWlog]
  have hC1 : 1 ≤ C := by dsimp [C]; linarith only [hVlog,hklog,h8log,hpT,hp]
  have hC7 : 7+p ≤ C := by dsimp [C]; linarith only [hVlog,hklog,h8log,hpT]
  have hbase : Real.log V0+Real.log (2+k)+Real.log 8+p*Real.log T+
      Real.log (2+W) ≤ C*H := by
    have h := mul_le_mul_of_nonneg_right hC1 hWlog
    dsimp [H]
    have hC' : Real.log V0+Real.log (2+k)+Real.log 8+p*Real.log T ≤ C := by
      dsimp [C]; linarith only [hp]
    nlinarith only [h,hC']
  refine ⟨hP,hsum.trans ?_⟩
  calc
    _ ≤ C*H+C*Real.log x :=
      add_le_add hbase (mul_le_mul_of_nonneg_right hC7 hxlog)
    _ ≤ C*H+C*Real.log (2/u) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hlogmesh (zero_le_one.trans hC1)) _
    _ = _ := by ring

#print axioms paired_total_length_bound
#print axioms paired_common_dictionary_log

/-- The concrete paired entropy sum with the entire common product
deduced from the mesh and length estimates, not assumed separately.
Only the degree estimate is still supplied by the row-norm argument. -/
theorem paired_dictionary_entropy_from_lengths
    (n : ℕ) (N D : Fin n → ℕ)
    (a u A Cd Q W V r V0 T p : ℝ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1) (hA : 0 ≤ A)
    (hCd : 0 ≤ Cd) (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hV : 1 ≤ V)
    (hr : 0 ≤ r) (hV0 : 1 ≤ V0) (hT : 1 ≤ T) (hp : 0 ≤ p)
    (hN : ∀ j, (N j:ℝ) ≤ A*(1/u^2)/(u^(-a))^(2*j.val))
    (hQmax : Q ≤ 2*(1+2/u^4)) (hVmax : V ≤ V0/u) (hrmax : r ≤ T/u)
    (hdegree : ∀ j, Real.log (2+(D j:ℝ)) ≤
      Cd*(u^(-a))^(j.val+1)*(1+Real.log (2+W)+u^(-a))) :
    let K := ∑ j, (N j:ℝ)
    let P := V*(2+K)*(2+Q)*(2+W*r^p)
    let H := 1+Real.log (2+W)
    let C := max Cd (8+p+Real.log V0+Real.log (2+(n:ℝ)*A)+Real.log 8+p*Real.log T)
    (∑ j, (N j:ℝ)*Real.log (P*(2+(D j:ℝ)))) ≤
      2*(n:ℝ)*A*C*(2+Real.log 2+1/a)*(1/u^2)*(u^(-a))^2*H := by
  intro K P H C
  let k := (n:ℝ)*A
  let C0 := 8+p+Real.log V0+Real.log (2+k)+Real.log 8+p*Real.log T
  have hK : 0 ≤ K := sum_nonneg (fun j _ => Nat.cast_nonneg (N j))
  have hKL : K ≤ k*(1/u^2) := paired_total_length_bound n N a u A ha hu hu1 hA hN
  obtain ⟨hP,hcommon⟩ := paired_common_dictionary_log u K Q W V r V0 T k p
    hu hu1 hK hQ hW hV hr hV0 hT (by positivity) hp hKL hQmax hVmax hrmax
  have hH : 1 ≤ H := by
    have h := Real.log_nonneg (show 1 ≤ 2+W by linarith only [hW])
    dsimp [H]; linarith only [h]
  have hlog : 0 ≤ Real.log (2/u) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hu).2
    linarith only [hu1]
  have hC : 0 ≤ C := hCd.trans (le_max_left _ _)
  have hcommon' : Real.log P ≤ C*(H+Real.log (2/u)) :=
    hcommon.trans (mul_le_mul_of_nonneg_right (show C0 ≤ C from le_max_right _ _)
      (add_nonneg (zero_le_one.trans hH) hlog))
  have hdegree' (j : Fin n) : Real.log (2+(D j:ℝ)) ≤
      C*(u^(-a))^(j.val+1)*(H+u^(-a)) := by
    have h := mul_le_mul_of_nonneg_right (show Cd ≤ C from le_max_left _ _)
      (show 0 ≤ (u^(-a))^(j.val+1) by positivity)
    exact (hdegree j).trans (mul_le_mul_of_nonneg_right h
      (add_nonneg (zero_le_one.trans hH) (Real.rpow_nonneg hu.le _)))
  exact paired_dictionary_entropy n N D a u A C H P ha hu hu1 hA hC hH hP hN hdegree' hcommon'

#print axioms paired_dictionary_entropy_from_lengths

/-- The degree envelopes for the two consecutive resolutions.
The factor two permits the union of the two neighbourhoods.
Only stages at most j contribute to the prefix envelope. -/
theorem paired_degree_prefix_from_stage_bounds
    (n : ℕ) (D : Fin n → ℕ) (b : Fin n → ℝ)
    (a u H M p : ℝ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1)
    (hH : 1 ≤ H) (hM : 0 ≤ M) (hp : 0 ≤ p)
    (hb0 : ∀ j, 0 ≤ b j)
    (hb : ∀ j, b j ≤ Real.exp (M*(H+u^(-a))))
    (hD : ∀ j, D j ≤ 2*∑ t : Fin n, if t.val ≤ j.val then
      ⌈1+(b t)^(8*((16*(⌈2*u^(-a)⌉₊:ℝ))^t.val*p)*(⌈2*u^(-a)⌉₊:ℝ))⌉₊ else 0) :
    let Cd := Real.log (6*(n:ℝ)+2)+24*p*(48:ℝ)^n*M
    ∀ j, Real.log (2+(D j:ℝ)) ≤ Cd*(u^(-a))^(j.val+1)*(H+u^(-a)) := by
  classical
  intro Cd j
  let X := u^(-a)
  let J := ⌈2*X⌉₊
  let B := Real.exp (M*(H+X))
  let r := 24*p*(48:ℝ)^n*X^(j.val+1)
  have hX : 1 ≤ X := (Real.rpow_zero u).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge hu hu1 (neg_nonpos.mpr ha.le))
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hJ : (J:ℝ) ≤ 3*X := by
    have hceil : (J:ℝ) < 2*X+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hceil,hX]
  have hB : 1 ≤ B := by
    dsimp [B]
    exact Real.one_le_exp (mul_nonneg hM (add_nonneg hH0 hX0))
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpower (t : Fin n) (ht : t.val ≤ j.val) :
      8*((16*(J:ℝ))^t.val*p)*(J:ℝ) ≤ r := by
    have h16 : 16*(J:ℝ) ≤ 48*X := by linarith only [hJ]
    have h48 : 1 ≤ (48:ℝ)*X := by linarith only [hX]
    have hpow : (16*(J:ℝ))^t.val ≤ (48*X)^j.val :=
      (pow_le_pow_left₀ (by positivity) h16 _).trans (pow_le_pow_right₀ h48 ht)
    have h48n : (48:ℝ)^j.val ≤ (48:ℝ)^n :=
      pow_le_pow_right₀ (by norm_num) j.isLt.le
    calc
      _ ≤ 8*((48*X)^j.val*p)*(3*X) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow hp) (by norm_num))
          hJ (by positivity) (by positivity)
      _ = 24*p*(48:ℝ)^j.val*X^(j.val+1) := by rw [mul_pow,pow_succ]; ring
      _ ≤ r := by
        unfold r
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h48n (by positivity)) (by positivity)
  have hBr : 1 ≤ B^r := by
    calc
      (1:ℝ) = (1:ℝ)^r := (Real.one_rpow r).symm
      _ ≤ _ := Real.rpow_le_rpow zero_le_one hB hr
  let g := fun t : Fin n => 1+(b t)^(8*((16*(J:ℝ))^t.val*p)*(J:ℝ))
  let L := ∑ t : Fin n, if t.val ≤ j.val then ⌈g t⌉₊ else 0
  have hL : (L:ℝ) ≤ (n:ℝ)*(2+B^r) := by
    calc
      _ = ∑ t : Fin n, ((if t.val ≤ j.val then ⌈g t⌉₊ else 0 : ℕ):ℝ) := by
        dsimp [L]; rw [Nat.cast_sum]
      _ ≤ ∑ _t : Fin n, (2+B^r) := by
        apply sum_le_sum
        intro t _
        by_cases ht : t.val ≤ j.val
        · rw [if_pos ht]
          have hgt : g t ≤ 1+B^r := add_le_add_left
            ((Real.rpow_le_rpow (hb0 t) (hb t) (by positivity)).trans
              (Real.rpow_le_rpow_of_exponent_le hB (hpower t ht))) 1
          have hg0 : 0 ≤ g t := add_nonneg zero_le_one (Real.rpow_nonneg (hb0 t) _)
          exact (Nat.ceil_lt_add_one hg0).le.trans (by linarith only [hgt])
        · simp only [if_neg ht,Nat.cast_zero]
          positivity
      _ = _ := by simp [sum_const,nsmul_eq_mul]; ring
  have hDL : (D j:ℝ) ≤ 2*(L:ℝ) := by
    have h : D j ≤ 2*L := hD j
    exact_mod_cast h
  have hDb : 2+(D j:ℝ) ≤ (6*(n:ℝ)+2)*B^r := by
    calc
      _ ≤ 2+2*((n:ℝ)*(2+B^r)) := by linarith only [hDL,hL]
      _ = 2*(n:ℝ)*B^r+(4*(n:ℝ)+2)*1 := by ring
      _ ≤ 2*(n:ℝ)*B^r+(4*(n:ℝ)+2)*B^r :=
        add_le_add_left (mul_le_mul_of_nonneg_left hBr (by positivity)) _
      _ = _ := by ring
  have hlog : Real.log (2+(D j:ℝ)) ≤ Real.log (6*(n:ℝ)+2)+r*(M*(H+X)) := by
    calc
      _ ≤ Real.log ((6*(n:ℝ)+2)*B^r) := Real.log_le_log (by positivity) hDb
      _ = _ := by
        rw [Real.log_mul (by positivity : 6*(n:ℝ)+2 ≠ 0)
          (Real.rpow_pos_of_pos hB0 r).ne',Real.log_rpow hB0]
        dsimp [B]; rw [Real.log_exp]
  have hlog0 : 0 ≤ Real.log (6*(n:ℝ)+2) := Real.log_nonneg (by
    have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    linarith only [h])
  have hXpow : 1 ≤ X^(j.val+1) := one_le_pow₀ hX
  have hHX : 1 ≤ H+X := by linarith only [hH,hX]
  have hfac : 1 ≤ X^(j.val+1)*(H+X) := one_le_mul_of_one_le_of_one_le hXpow hHX
  calc
    _ ≤ Real.log (6*(n:ℝ)+2)+r*(M*(H+X)) := hlog
    _ ≤ Real.log (6*(n:ℝ)+2)*(X^(j.val+1)*(H+X))+r*(M*(H+X)) := by
      exact add_le_add_right (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hfac hlog0) _
    _ = _ := by dsimp [Cd,r,X]; ring

#print axioms paired_degree_prefix_from_stage_bounds

/-- Explicit logarithmic bound for the common stage growth factor
of Section 5. The mesh controls the chosen J and the reciprocal
discarded fraction. The latter bound is polynomial in the mesh. -/
theorem paired_stage_growth_log
    (J : ℕ) (a u w O : ℝ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1) (hw : 0 < w)
    (hJ : 1 ≤ J) (hJmax : (J:ℝ) ≤ 3*u^(-a))
    (hO : 1 ≤ O) (hwmax : 1/w ≤ O*(1/u)^2) :
    let A := 40*(J:ℝ)*w^(-2:ℝ)*((2:ℝ)^(2*J-1)*max 2 (1/(4*u)))
    let T := 1+4*A/u+A/u^2
    1 ≤ T ∧ Real.log T ≤
      (Real.log 401+3+2*Real.log O+6*Real.log 2+
        7*(Real.log 2+1/a))*u^(-a) := by
  intro A T
  let x := 1/u
  let X := u^(-a)
  let G := (J:ℝ)*O^2*(2:ℝ)^(2*J)
  have hx : 1 ≤ x := (le_div_iff₀ hu).2 (by simpa only [one_mul] using hu1)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hX : 1 ≤ X := (Real.rpow_zero u).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge hu hu1 (neg_nonpos.mpr ha.le))
  have hJ1 : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hJ1 (one_le_pow₀ hO)) (one_le_pow₀ (by norm_num))
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hw2 : w^(-2:ℝ) ≤ O^2*x^4 := by
    have he : w^(-2:ℝ) = (1/w)^2 := by
      rw [Real.rpow_neg hw.le,show (2:ℝ) = (2:ℕ) by norm_num,Real.rpow_natCast]
      rw [div_pow,one_pow,one_div]
    rw [he]
    calc
      _ ≤ (O*x^2)^2 := pow_le_pow_left₀ (by positivity) hwmax 2
      _ = _ := by ring
  have hmax : max 2 (1/(4*u)) ≤ 2*x := by
    apply max_le
    · linarith only [hx]
    · calc
        _ ≤ 1/u := div_le_div_of_nonneg_left (by norm_num) hu (by linarith only [hu])
        _ ≤ _ := by change x ≤ 2*x; linarith only [hx]
  have hpow : (2:ℝ)^(2*J-1) ≤ (2:ℝ)^(2*J) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hAb : A ≤ 80*G*x^5 := by
    have hq : (2:ℝ)^(2*J-1)*max 2 (1/(4*u)) ≤ (2:ℝ)^(2*J)*(2*x) :=
      mul_le_mul hpow hmax (by positivity) (by positivity)
    calc
      _ ≤ 40*(J:ℝ)*(O^2*x^4)*((2:ℝ)^(2*J)*(2*x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw2 (by positivity)) hq
          (by positivity) (by positivity)
      _ = _ := by dsimp [G]; ring
  have hT : 1 ≤ T := by
    dsimp [T]
    have h1 : 0 ≤ 4*A/u := by positivity
    have h2 : 0 ≤ A/u^2 := by positivity
    linarith only [h1,h2]
  have hx6 : x^6 ≤ x^7 := pow_le_pow_right₀ hx (by norm_num)
  have hTbound : T ≤ 401*G*x^7 := by
    have h1 : 4*A/u ≤ 320*G*x^6 := by
      calc
        _ = 4*A*x := by dsimp [x]; ring
        _ ≤ 4*(80*G*x^5)*x := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAb (by norm_num)) hx0.le
        _ = _ := by ring
    have h2 : A/u^2 ≤ 80*G*x^7 := by
      calc
        _ = A*x^2 := by dsimp [x]; ring
        _ ≤ (80*G*x^5)*x^2 := mul_le_mul_of_nonneg_right hAb (by positivity)
        _ = _ := by ring
    have h3 : 320*G*x^6 ≤ 320*G*x^7 :=
      mul_le_mul_of_nonneg_left hx6 (by positivity)
    have h4 : 1 ≤ G*x^7 := one_le_mul_of_one_le_of_one_le hG (one_le_pow₀ hx)
    change 1+4*A/u+A/u^2 ≤ _
    linarith only [h1,h2,h3,h4]
  have hlogT : Real.log T ≤ Real.log 401+Real.log (J:ℝ)+2*Real.log O+
      (2*(J:ℝ))*Real.log 2+7*Real.log x := by
    calc
      _ ≤ Real.log (401*G*x^7) := Real.log_le_log (zero_lt_one.trans_le hT) hTbound
      _ = _ := by
        have hG' : G ≠ 0 := (zero_lt_one.trans_le hG).ne'
        rw [Real.log_mul (mul_ne_zero (by norm_num : (401:ℝ) ≠ 0) hG') (pow_pos hx0 _).ne',
          Real.log_mul (by norm_num : (401:ℝ) ≠ 0) hG',Real.log_pow]
        dsimp [G]
        rw [Real.log_mul (mul_ne_zero (zero_lt_one.trans_le hJ1).ne'
          (pow_pos (zero_lt_one.trans_le hO) _).ne') (by positivity : (2:ℝ)^(2*J) ≠ 0),
          Real.log_mul (zero_lt_one.trans_le hJ1).ne' (pow_pos (zero_lt_one.trans_le hO) _).ne',
          Real.log_pow,Real.log_pow]
        push_cast; ring
  have hlogJ : Real.log (J:ℝ) ≤ 3*X := by
    have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hJ1)
    linarith only [h,hJmax]
  have hlog2 : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hlogO : 0 ≤ Real.log O := Real.log_nonneg hO
  have hlog401 : 0 ≤ Real.log (401:ℝ) := Real.log_nonneg (by norm_num)
  have hlogx : Real.log x ≤ (Real.log 2+1/a)*X := by
    apply le_trans _ (paired_mesh_log_absorption a u ha hu hu1)
    apply Real.log_le_log hx0
    dsimp [x]
    exact div_le_div_of_nonneg_right (by norm_num) hu.le
  have hJlog2 := mul_le_mul_of_nonneg_right hJmax hlog2
  have h401 := mul_le_mul_of_nonneg_left hX hlog401
  have hOlog := mul_le_mul_of_nonneg_left hX hlogO
  refine ⟨hT,hlogT.trans ?_⟩
  nlinarith only [hlogJ,hlogx,hJlog2,h401,hOlog]

#print axioms paired_stage_growth_log

/-- Convert the successive moment majorants into one exponential
bound for the fixed depth. This is the input of the degree lemma. -/
theorem paired_stage_base_exp
    (n : ℕ) (b : Fin n → ℝ) (X H R T L : ℝ)
    (hX : 1 ≤ X) (hH : 1 ≤ H) (hR : 1 ≤ R) (hT : 1 ≤ T) (hL : 0 ≤ L)
    (hlogR : Real.log R ≤ H) (hlogT : Real.log T ≤ L*X)
    (hb : ∀ j, b j ≤ R*T^(j.val+1)) :
    ∀ j, b j ≤ Real.exp ((1+(n:ℝ)*L)*(H+X)) := by
  intro j
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hj : (j.val:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hlog : Real.log (R*T^(j.val+1)) ≤ (1+(n:ℝ)*L)*(H+X) := by
    rw [Real.log_mul hR0.ne' (pow_pos hT0 _).ne',Real.log_pow]
    push_cast
    have h1 : ((j.val:ℝ)+1)*Real.log T ≤ (n:ℝ)*(L*X) :=
      mul_le_mul hj hlogT (Real.log_nonneg hT) (Nat.cast_nonneg n)
    have h2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) hL) hH0
    nlinarith only [hlogR,h1,h2,hX0]
  exact (hb j).trans (by
    rw [← Real.exp_log (mul_pos hR0 (pow_pos hT0 _))]
    exact Real.exp_le_exp.mpr hlog)

#print axioms paired_stage_base_exp

/-- The entropy sum with both the common factors and the degrees
deduced from the explicit layer envelopes. The remaining input is
the stage base estimate from the successive row-norm bounds. -/
theorem paired_dictionary_entropy_from_stage_bounds
    (n : ℕ) (N D : Fin n → ℕ) (b : Fin n → ℝ)
    (a u A M Q W V r V0 T p : ℝ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hV : 1 ≤ V)
    (hr : 0 ≤ r) (hV0 : 1 ≤ V0) (hT : 1 ≤ T) (hp : 0 ≤ p)
    (hN : ∀ j, (N j:ℝ) ≤ A*(1/u^2)/(u^(-a))^(2*j.val))
    (hQmax : Q ≤ 2*(1+2/u^4)) (hVmax : V ≤ V0/u) (hrmax : r ≤ T/u)
    (hb0 : ∀ j, 0 ≤ b j)
    (hb : ∀ j, b j ≤ Real.exp (M*(1+Real.log (2+W)+u^(-a))))
    (hD : ∀ j, D j ≤ 2*∑ t : Fin n, if t.val ≤ j.val then
      ⌈1+(b t)^(8*((16*(⌈2*u^(-a)⌉₊:ℝ))^t.val*p)*(⌈2*u^(-a)⌉₊:ℝ))⌉₊ else 0) :
    let K := ∑ j, (N j:ℝ)
    let P := V*(2+K)*(2+Q)*(2+W*r^p)
    let H := 1+Real.log (2+W)
    let Cd := Real.log (6*(n:ℝ)+2)+24*p*(48:ℝ)^n*M
    let C := max Cd (8+p+Real.log V0+Real.log (2+(n:ℝ)*A)+Real.log 8+p*Real.log T)
    (∑ j, (N j:ℝ)*Real.log (P*(2+(D j:ℝ)))) ≤
      2*(n:ℝ)*A*C*(2+Real.log 2+1/a)*(1/u^2)*(u^(-a))^2*H := by
  intro K P H Cd C
  have hH : 1 ≤ H := by
    have h := Real.log_nonneg (show 1 ≤ 2+W by linarith only [hW])
    dsimp [H]; linarith only [h]
  have hCd : 0 ≤ Cd := by
    have hlog : 0 ≤ Real.log (6*(n:ℝ)+2) := Real.log_nonneg (by
      have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
      linarith only [h])
    dsimp [Cd]; positivity
  have hd := paired_degree_prefix_from_stage_bounds n D b a u H M p
    ha hu hu1 hH hM hp hb0 hb hD
  exact paired_dictionary_entropy_from_lengths n N D a u A Cd Q W V r V0 T p
    ha hu hu1 hA hCd hQ hW hV hr hV0 hT hp hN hQmax hVmax hrmax hd

#print axioms paired_dictionary_entropy_from_stage_bounds

/-- Scalar data of the localized iteration, kept independent of the
dictionary construction so that the arithmetic can be verified separately. -/
noncomputable def pairedStageBudget (J : ℕ) (w u s R : ℝ) : ℝ :=
  40*(J:ℝ)*w^(-2:ℝ)*((2:ℝ)^(2*J-1)*max 2 (s^2/(4*u)))*R

noncomputable def pairedLayerRadius (a u : ℝ) (t : ℕ) : ℝ :=
  u^(a*(t:ℝ))

noncomputable def pairedLayerMoment (J : ℕ) (a u w R : ℝ) : ℕ → ℝ
  | 0 => R
  | t+1 => 4*pairedStageBudget J w u (pairedLayerRadius a u t)
      (pairedLayerMoment J a u w R t)/u

noncomputable def pairedStageUniformFactor (J : ℕ) (ω u : ℝ) : ℝ :=
  40*(J:ℝ)*ω^(-2:ℝ)*(2^(2*J-1)*max 2 (1/(4*u)))

noncomputable def pairedStageGrowthFactor (J : ℕ) (ω u : ℝ) : ℝ :=
  1+4*pairedStageUniformFactor J ω u/u+pairedStageUniformFactor J ω u/u^2

/-- Explicit logarithmic growth majorant of the successive moment bounds.
The base entering a degree at stage t is at most R times T^(t+1). -/
theorem paired_stage_growth_bound (J : ℕ) (a u ω R : ℝ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1) (hw : 0 < ω)
    (hR : 1 ≤ R) :
    let T := pairedStageGrowthFactor J ω u
    1 ≤ T ∧
    (∀ t : ℕ,
      0 ≤ pairedStageBudget J ω u (pairedLayerRadius a u t) (pairedLayerMoment J a u ω R t)/u^2 ∧
      pairedStageBudget J ω u (pairedLayerRadius a u t) (pairedLayerMoment J a u ω R t)/u^2
        ≤ R*T^(t+1)) := by
  intro T
  let A := pairedStageUniformFactor J ω u
  let Z := pairedLayerMoment J a u ω R
  have hA : 0 ≤ A := by unfold A pairedStageUniformFactor; positivity
  have hA1 : 0 ≤ 4*A/u := by positivity
  have hA2 : 0 ≤ A/u^2 := by positivity
  have hT : 1 ≤ T := by
    change 1 ≤ 1+4*A/u+A/u^2
    linarith only [hA1,hA2]
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hTA : 4*A/u ≤ T := by
    change 4*A/u ≤ 1+4*A/u+A/u^2
    linarith only [hA2]
  have hTB : A/u^2 ≤ T := by
    change A/u^2 ≤ 1+4*A/u+A/u^2
    linarith only [hA1]
  have hstage (t : ℕ) (z : ℝ) (hz : 0 ≤ z) :
      0 ≤ pairedStageBudget J ω u (pairedLayerRadius a u t) z ∧
      pairedStageBudget J ω u (pairedLayerRadius a u t) z ≤ A*z := by
    have hs0 : 0 ≤ pairedLayerRadius a u t := Real.rpow_nonneg hu.le _
    have hs1 : pairedLayerRadius a u t ≤ 1 :=
      Real.rpow_le_one hu.le hu1 (by positivity)
    have hs2 : (pairedLayerRadius a u t)^2 ≤ 1 := by
      nlinarith only [mul_nonneg hs0 (sub_nonneg.mpr hs1),hs1]
    have hmax : max 2 ((pairedLayerRadius a u t)^2/(4*u)) ≤ max 2 (1/(4*u)) :=
      max_le_max le_rfl (div_le_div_of_nonneg_right hs2 (by positivity))
    constructor
    · unfold pairedStageBudget; positivity
    · unfold pairedStageBudget A pairedStageUniformFactor
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmax (by positivity))
          (by positivity)) hz
  have hZ (t : ℕ) : 0 ≤ Z t ∧ Z t ≤ R*T^t := by
    induction t with
    | zero =>
      change 0 ≤ R ∧ R ≤ R*T^0
      exact ⟨zero_le_one.trans hR,by simp⟩
    | succ t ih =>
      have hP := hstage t (Z t) ih.1
      change 0 ≤ 4*pairedStageBudget J ω u (pairedLayerRadius a u t) (Z t)/u ∧
        4*pairedStageBudget J ω u (pairedLayerRadius a u t) (Z t)/u ≤ R*T^(t+1)
      refine ⟨div_nonneg (mul_nonneg (by norm_num) hP.1) hu.le,?_⟩
      calc
        _ ≤ 4*(A*Z t)/u := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hP.2 (by norm_num)) hu.le
        _ = (4*A/u)*Z t := by ring
        _ ≤ T*(R*T^t) := mul_le_mul hTA ih.2 ih.1 hT0
        _ = _ := by rw [pow_succ]; ring
  refine ⟨hT,?_⟩
  intro t
  have hP := hstage t (Z t) (hZ t).1
  refine ⟨div_nonneg hP.1 (sq_nonneg u),?_⟩
  calc
    _ ≤ (A*Z t)/u^2 := div_le_div_of_nonneg_right hP.2 (sq_nonneg u)
    _ = (A/u^2)*Z t := by ring
    _ ≤ T*(R*T^t) := mul_le_mul hTB (hZ t).2 (hZ t).1 hT0
    _ = _ := by rw [pow_succ]; ring

#print axioms paired_stage_growth_bound

/-- The reciprocal discard fraction at the two dyadic mesh indices. -/
theorem paired_dyadic_discard_bound (l v : ℕ) (u c d : ℝ)
    (hu : 0 < u) (hc : 0 < c) (hd : 0 < d)
    (hm : u*((2:ℝ)^l)*((2:ℝ)^v) ≤ 1) :
    let w := c/(d*((l:ℝ)+1)^2*((v:ℝ)+1)^2)
    0 < w ∧ 1/w ≤ max 1 (d/c)*(1/u)^2 := by
  intro w
  have hpow (k : ℕ) : (k:ℝ)+1 ≤ (2:ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith only [ih,hk]
  have hprod : ((l:ℝ)+1)*((v:ℝ)+1) ≤ 1/u := by
    apply (le_div_iff₀ hu).2
    have h := mul_le_mul (hpow l) (hpow v) (by positivity) (by positivity)
    have hh := mul_le_mul_of_nonneg_right h hu.le
    nlinarith only [hh,hm]
  have hs := pow_le_pow_left₀ (show 0 ≤ ((l:ℝ)+1)*((v:ℝ)+1) by positivity) hprod 2
  refine ⟨by dsimp [w]; positivity,?_⟩
  calc
    1/w = (d/c)*(((l:ℝ)+1)*((v:ℝ)+1))^2 := by
      dsimp [w]; field_simp; ring
    _ ≤ (d/c)*(1/u)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

#print axioms paired_dyadic_discard_bound

/-- The actual recursively generated stage bases satisfy the exponential
bound needed by the refined dictionary degree estimate. -/
theorem paired_recursive_stage_exp (n : ℕ) (a u w O R H : ℝ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1) (hw : 0 < w)
    (hO : 1 ≤ O) (hwmax : 1/w ≤ O*(1/u)^2)
    (hR : 1 ≤ R) (hH : 1 ≤ H) (hlogR : Real.log R ≤ H) :
    let J := ⌈2*u^(-a)⌉₊
    let L := Real.log 401+3+2*Real.log O+6*Real.log 2+
      7*(Real.log 2+1/a)
    let b := fun j : Fin n => pairedStageBudget J w u (pairedLayerRadius a u j.val)
      (pairedLayerMoment J a u w R j.val)/u^2
    (∀ j, 0 ≤ b j) ∧
    (∀ j, b j ≤ Real.exp ((1+(n:ℝ)*L)*(H+u^(-a)))) := by
  intro J L b
  have hX : 1 ≤ u^(-a) := (Real.rpow_zero u).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge hu hu1 (neg_nonpos.mpr ha.le))
  have hJmax : (J:ℝ) ≤ 3*u^(-a) := by
    have hceil : (J:ℝ) < 2*u^(-a)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hceil,hX]
  have hJ : 1 ≤ J := by
    have hc : 2*u^(-a) ≤ (J:ℝ) := Nat.le_ceil _
    have h : (1:ℝ) ≤ (J:ℝ) := by linarith only [hc,hX]
    exact_mod_cast h
  have hL : 0 ≤ L := by
    have h1 := Real.log_nonneg (show (1:ℝ) ≤ 401 by norm_num)
    have h2 := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    have h3 := Real.log_nonneg hO
    dsimp [L]; positivity
  obtain ⟨hT,hgrowth⟩ := paired_stage_growth_bound J a u w R ha hu hu1 hw hR
  have hlogT : Real.log (pairedStageGrowthFactor J w u) ≤ L*u^(-a) :=
    (paired_stage_growth_log J a u w O ha hu hu1 hw hJ hJmax hO hwmax).2
  exact ⟨fun j => (hgrowth j.val).1,
    paired_stage_base_exp n b (u^(-a)) H R (pairedStageGrowthFactor J w u) L
      hX hH hR hT hL hlogR hlogT (fun j => (hgrowth j.val).2)⟩

#print axioms paired_recursive_stage_exp


/-- Constants and degree envelopes used for the actual recursive stages. -/
noncomputable def pairedStageLogConstant (a O : ℝ) : ℝ :=
  Real.log 401+3+2*Real.log O+6*Real.log 2+7*(Real.log 2+1/a)

noncomputable def pairedConcreteStageBase (a u w W p : ℝ) (t : ℕ) : ℝ :=
  let J := ⌈2*u^(-a)⌉₊
  pairedStageBudget J w u (pairedLayerRadius a u t)
    (pairedLayerMoment J a u w (W^(1/p)) t)/u^2

noncomputable def pairedDictionaryConstant (n : ℕ) (a A O V0 T p : ℝ) : ℝ :=
  max (Real.log (6*(n:ℝ)+2)+24*p*(48:ℝ)^n*(1+(n:ℝ)*pairedStageLogConstant a O))
    (8+p+Real.log V0+Real.log (2+(n:ℝ)*A)+Real.log 8+p*Real.log T)

noncomputable def pairedDictionaryProduct (n : ℕ) (N : Fin n → ℕ)
    (Q W V r p : ℝ) : ℝ :=
  V*(2+∑ j, (N j:ℝ))*(2+Q)*(2+W*r^p)

/-- Both logarithmic charges of the simultaneous dictionaries now follow
from their concrete length and degree envelopes and the initial moment W.
No independent exponential estimate of the stages is assumed. -/
theorem paired_recursive_dictionary_controls
    (n : ℕ) (N D : Fin n → ℕ) (a u A w O Q W V r V0 T p : ℝ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1) (hA : 0 ≤ A)
    (hw : 0 < w) (hO : 1 ≤ O) (hwmax : 1/w ≤ O*(1/u)^2)
    (hW : 1 ≤ W) (hp : 1 ≤ p) (hQ : 0 ≤ Q) (hV : 1 ≤ V)
    (hr : 0 ≤ r) (hV0 : 1 ≤ V0) (hT : 1 ≤ T)
    (hN : ∀ j, (N j:ℝ) ≤ A*(1/u^2)/(u^(-a))^(2*j.val))
    (hQmax : Q ≤ 2*(1+2/u^4)) (hVmax : V ≤ V0/u) (hrmax : r ≤ T/u)
    (hD : ∀ j, D j ≤ 2*∑ t : Fin n, if t.val ≤ j.val then
      ⌈1+(pairedConcreteStageBase a u w W p t.val)^
        (8*((16*(⌈2*u^(-a)⌉₊:ℝ))^t.val*p)*(⌈2*u^(-a)⌉₊:ℝ))⌉₊ else 0) :
    let H := 1+Real.log (2+W)
    let C := pairedDictionaryConstant n a A O V0 T p
    let P := pairedDictionaryProduct n N Q W V r p
    0 ≤ C ∧ 1 ≤ H ∧ 1 ≤ P ∧
      (∀ j, Real.log (2+(D j:ℝ)) ≤ C*(u^(-a))^(j.val+1)*(H+u^(-a))) ∧
      Real.log P ≤ C*(H+Real.log (2/u)) := by
  intro H C P
  let R := W^(1/p)
  let L := pairedStageLogConstant a O
  let M := 1+(n:ℝ)*L
  let Cd := Real.log (6*(n:ℝ)+2)+24*p*(48:ℝ)^n*M
  let Cc := 8+p+Real.log V0+Real.log (2+(n:ℝ)*A)+Real.log 8+p*Real.log T
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hH : 1 ≤ H := by
    have h := Real.log_nonneg (show 1 ≤ 2+W by linarith only [hW])
    dsimp [H]; linarith only [h]
  have hR : 1 ≤ R := by
    dsimp [R]
    calc
      (1:ℝ) = (1:ℝ)^(1/p) := (Real.one_rpow _).symm
      _ ≤ _ := Real.rpow_le_rpow zero_le_one hW (by positivity)
  have hlogR : Real.log R ≤ H := by
    have hp1 : 1/p ≤ 1 := (div_le_iff₀ hp0).2 (by simpa only [one_mul] using hp)
    have hlogW := Real.log_nonneg hW
    have hlogW' := Real.log_le_log hW0 (show W ≤ 2+W by linarith)
    dsimp [R,H]
    rw [Real.log_rpow hW0]
    have h := mul_le_mul_of_nonneg_right hp1 hlogW
    linarith only [h,hlogW']
  have hL : 0 ≤ L := by
    have h1 := Real.log_nonneg (show (1:ℝ) ≤ 401 by norm_num)
    have h2 := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    have h3 := Real.log_nonneg hO
    dsimp [L,pairedStageLogConstant]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hCd : 0 ≤ Cd := by
    have hlog : 0 ≤ Real.log (6*(n:ℝ)+2) := Real.log_nonneg (by
      have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
      linarith only [h])
    dsimp [Cd]; positivity
  have hC : 0 ≤ C := hCd.trans (le_max_left Cd Cc)
  obtain ⟨hb0,hb⟩ := paired_recursive_stage_exp n a u w O R H ha hu hu1 hw hO hwmax hR hH hlogR
  have hd := paired_degree_prefix_from_stage_bounds n D
    (fun j => pairedConcreteStageBase a u w W p j.val) a u H M p
    ha hu hu1 hH hM hp0.le hb0 hb hD
  have hK := paired_total_length_bound n N a u A ha hu hu1 hA hN
  have hK0 : 0 ≤ ∑ j, (N j:ℝ) := sum_nonneg (fun j _ => Nat.cast_nonneg _)
  obtain ⟨hP,hcommon⟩ := paired_common_dictionary_log u (∑ j, (N j:ℝ))
    Q W V r V0 T ((n:ℝ)*A) p hu hu1 hK0 hQ hW0.le hV hr hV0 hT
    (by positivity) hp0.le hK hQmax hVmax hrmax
  refine ⟨hC,hH,hP,?_,?_⟩
  · intro j
    exact (hd j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Cd Cc) (by positivity)) (by positivity))
  · have hlog : 0 ≤ Real.log (2/u) := Real.log_nonneg
      ((le_div_iff₀ hu).2 (by linarith only [hu1]))
    exact hcommon.trans (mul_le_mul_of_nonneg_right (le_max_right Cd Cc) (by positivity))

#print axioms paired_recursive_dictionary_controls

/-- Localized discrepancy with the actual dyadic discard fraction and
recursive degree bounds, rather than separate entropy hypotheses. -/
theorem paired_recursive_dyadic_discrepancy {R I : Type*}
    [DecidableEq R] [Fintype I]
    (n l v : ℕ) (S : Finset R) (b : R → I → ℝ) (chi g : I → ℝ)
    (nu : R → Fin n → ℕ) (N D : Fin n → ℕ) (lam : R → ℝ)
    (a c tau t A c0 d Q W V r V0 T B F p : ℝ)
    (ha : 0 < a) (hc : 0 < c) (htau : 0 < tau) (ht : 0 < t)
    (hu1 : c*tau*t ≤ 1) (hmesh : (c*tau*t)*(2:ℝ)^l*(2:ℝ)^v ≤ 1)
    (hc0 : 0 < c0) (hd : 0 < d) (hA : 0 ≤ A)
    (hW : 1 ≤ W) (hp : 1 ≤ p) (hQ : 0 ≤ Q) (hV : 1 ≤ V)
    (hr : 0 ≤ r) (hV0 : 1 ≤ V0) (hT : 1 ≤ T) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hN : ∀ j, (N j:ℝ) ≤ A*(1/(c*tau*t)^2)/((c*tau*t)^(-a))^(2*j.val))
    (hQmax : Q ≤ 2*(1+2/(c*tau*t)^4))
    (hVmax : V ≤ V0/(c*tau*t)) (hrmax : r ≤ T/(c*tau*t))
    (hD : ∀ j, D j ≤ 2*∑ k : Fin n, if k.val ≤ j.val then
      ⌈1+(pairedConcreteStageBase a (c*tau*t)
        (c0/(d*((l:ℝ)+1)^2*((v:ℝ)+1)^2)) W p k.val)^
        (8*((16*(⌈2*(c*tau*t)^(-a)⌉₊:ℝ))^k.val*p)*(⌈2*(c*tau*t)^(-a)⌉₊:ℝ))⌉₊ else 0)
    (hprofile : ∀ j, (∑ k ∈ S, nu k j) ≤ N j)
    (hlam : ∀ k ∈ S, 0 ≤ lam k)
    (hcost : ∀ k ∈ S, (lam k)^2 ≤
      32*∑ j, (nu k j:ℝ)*Real.log (pairedDictionaryProduct n N Q W V r p*(2+(D j:ℝ))))
    (hchi : ∀ k ∈ S, |∑ i, chi i*b k i| ≤
      lam k*Real.sqrt (∑ i, (b k i)^2))
    (hg : ∀ i, (∑ k ∈ S, b k i) = g i)
    (hE : (∑ k ∈ S, ∑ i, (b k i)^2) ≤ B*F*tau^2*(t^(p/2))^2) :
    let C := pairedDictionaryConstant n a A (max 1 (d/c0)) V0 T p
    let H := 1+Real.log (2+W)
    let K := 2*(n:ℝ)*A*C*(2+Real.log 2+1/a)*(c^(-1-a))^2
    |∑ i, chi i*g i| ≤
      Real.sqrt (32*K*B*H)*tau^(-a)*t^(p/2-1-a)*Real.sqrt F := by
  intro C H K
  let u := c*tau*t
  let w := c0/(d*((l:ℝ)+1)^2*((v:ℝ)+1)^2)
  let O := max 1 (d/c0)
  let P := pairedDictionaryProduct n N Q W V r p
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨hw,hwmax⟩ := paired_dyadic_discard_bound l v u c0 d hu hc0 hd hmesh
  obtain ⟨hC,hH,hP,hdegree,hcommon⟩ := paired_recursive_dictionary_controls n N D
    a u A w O Q W V r V0 T p ha hu hu1 hA hw (le_max_left _ _) hwmax
    hW hp hQ hV hr hV0 hT hN hQmax hVmax hrmax hD
  exact paired_dictionary_scaled_discrepancy n S b chi g nu N D lam a c tau t A C H P B F p
    ha hc htau ht hu1 hA hC hH hP hB hF hN hdegree hcommon hprofile hlam hcost hchi hg hE

#print axioms paired_recursive_dyadic_discrepancy


/-- A rooted coloring bound applies to every realized record by selecting
one nonzero coordinate. The threshold is computed from its profile. -/
theorem paired_record_threshold {I : Type*} [Fintype I] {n : ℕ}
    (S : Finset ((I → ℝ) × (Fin n → ℕ)))
    (G : I → Finset ((I → ℝ) × (Fin n → ℕ))) (chi : I → ℝ)
    (L U : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j) (hU : ∀ j, L j ≤ U j)
    (hne : ∀ k ∈ S, ∃ i, k.1 i ≠ 0)
    (hnz : ∀ k ∈ S, k.2 ≠ 0)
    (hroot : ∀ k ∈ S, ∀ i, k.1 i ≠ 0 → k ∈ G i)
    (hcolor : ∀ i, ∀ k ∈ G i, k.2 ≠ 0 →
      |∑ j, chi j*k.1 j| ≤ Real.sqrt (32*∑ j, (k.2 j:ℝ)*L j) *
        Real.sqrt (∑ j, (k.1 j)^2)) :
    let lam := fun k : (I → ℝ) × (Fin n → ℕ) => Real.sqrt (32*∑ j, (k.2 j:ℝ)*L j)
    (∀ k ∈ S, 0 ≤ lam k) ∧
    (∀ k ∈ S, (lam k)^2 ≤ 32*∑ j, (k.2 j:ℝ)*U j) ∧
    (∀ k ∈ S, |∑ j, chi j*k.1 j| ≤ lam k*Real.sqrt (∑ j, (k.1 j)^2)) := by
  intro lam
  refine ⟨fun _ _ => Real.sqrt_nonneg _,?_,?_⟩
  · intro k _
    have h : 0 ≤ ∑ j, (k.2 j:ℝ)*L j :=
      sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hL j))
    dsimp [lam]
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) h)]
    exact mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hU j) (Nat.cast_nonneg _))) (by norm_num)
  · intro k hk
    obtain ⟨i,hi⟩ := hne k hk
    exact hcolor i k (hroot k hk i hi) (hnz k hk)

#print axioms paired_record_threshold

/-- Discrepancy for two consecutive resolutions from rooted records and band localization. -/
theorem paired_grid_band_discrepancy {I : Type*} [Fintype I] [DecidableEq I]
    (n l v : ℕ) (S : Finset ((I → ℝ) × (Fin n → ℕ)))
    (G : I → Finset ((I → ℝ) × (Fin n → ℕ)))
    (chi z x y : I → ℝ) (f : ℝ → ℝ) (N D : Fin n → ℕ) (L : Fin n → ℝ)
    (a c tau t A c0 d Q W V r V0 T p lip J : ℝ)
    (ha : 0 < a) (hc : 0 < c) (htau : 0 < tau) (ht : 0 < t)
    (hu1 : c*tau*t ≤ 1) (hmesh : (c*tau*t)*(2:ℝ)^l*(2:ℝ)^v ≤ 1)
    (hc0 : 0 < c0) (hd : 0 < d) (hA : 0 ≤ A)
    (hW : 1 ≤ W) (hp : 1 ≤ p) (hQ : 0 ≤ Q) (hV : 1 ≤ V)
    (hr : 0 ≤ r) (hV0 : 1 ≤ V0) (hT : 1 ≤ T)
    (hN : ∀ j, (N j:ℝ) ≤ A*(1/(c*tau*t)^2)/((c*tau*t)^(-a))^(2*j.val))
    (hQmax : Q ≤ 2*(1+2/(c*tau*t)^4))
    (hVmax : V ≤ V0/(c*tau*t)) (hrmax : r ≤ T/(c*tau*t))
    (hD : ∀ j, D j ≤ 2*∑ k : Fin n, if k.val ≤ j.val then
      ⌈1+(pairedConcreteStageBase a (c*tau*t)
        (c0/(d*((l:ℝ)+1)^2*((v:ℝ)+1)^2)) W p k.val)^
        (8*((16*(⌈2*(c*tau*t)^(-a)⌉₊:ℝ))^k.val*p)*(⌈2*(c*tau*t)^(-a)⌉₊:ℝ))⌉₊ else 0)
    (hprofile : ∀ j, (∑ k ∈ S, k.2 j) ≤ N j)
    (hL : ∀ j, 0 ≤ L j)
    (hU : ∀ j, L j ≤ Real.log (pairedDictionaryProduct n N Q W V r p*(2+(D j:ℝ))))
    (hne : ∀ k ∈ S, ∃ i, k.1 i ≠ 0)
    (hnz : ∀ k ∈ S, k.2 ≠ 0)
    (hroot : ∀ k ∈ S, ∀ i, k.1 i ≠ 0 → k ∈ G i)
    (hcolor : ∀ i, ∀ k ∈ G i, k.2 ≠ 0 →
      |∑ j, chi j*k.1 j| ≤ Real.sqrt (32*∑ j, (k.2 j:ℝ)*L j) *
        Real.sqrt (∑ j, (k.1 j)^2))
    (hdis : ∀ k ∈ S, ∀ m ∈ S, ∀ i, k.1 i ≠ 0 → m.1 i ≠ 0 → k = m)
    (hg : ∀ i, (∑ k ∈ S, k.1 i) = f (x i)-f (y i))
    (hf : ∀ q, f q ≠ 0 → t/2 ≤ |q| ∧ |q| ≤ 2*t)
    (hlip : 0 ≤ lip) (hJ : 0 ≤ J) (hsmall : 2*tau*t ≤ t/4)
    (hx : ∀ i, |x i-z i| ≤ tau*t) (hy : ∀ i, |y i-z i| ≤ 2*tau*t)
    (hLip : ∀ q e, |f q-f e| ≤ lip*|q-e|) (hlipJ : lip ≤ J*t^(p-1)) :
    let C := pairedDictionaryConstant n a A (max 1 (d/c0)) V0 T p
    let H := 1+Real.log (2+W)
    let K := 2*(n:ℝ)*A*C*(2+Real.log 2+1/a)*(c^(-1-a))^2
    let B := 9*J^2*(4:ℝ)^p
    let F := ∑ i ∈ univ.filter (fun i => t/4 ≤ |z i| ∧ |z i| ≤ 3*t), |z i|^p
    |∑ i, chi i*(f (x i)-f (y i))| ≤
      Real.sqrt (32*K*B*H)*tau^(-a)*t^(p/2-1-a)*Real.sqrt F := by
  classical
  intro C H K B F
  have hF : 0 ≤ F := sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hlam,hcost,hchi⟩ := paired_record_threshold S G chi L
    (fun j => Real.log (pairedDictionaryProduct n N Q W V r p*(2+(D j:ℝ))))
    hL hU hne hnz hroot hcolor
  have hE := paired_scaled_localized_energy S Prod.fst z x y f p t tau lip J
    hp0 ht htau.le hlip hJ hsmall hx hy hf hLip hlipJ hdis hg
  exact paired_recursive_dyadic_discrepancy n l v S Prod.fst chi (fun i => f (x i)-f (y i))
    Prod.snd N D (fun k => Real.sqrt (32*∑ j, (k.2 j:ℝ)*L j))
    a c tau t A c0 d Q W V r V0 T B F p ha hc htau ht hu1 hmesh hc0 hd hA
    hW hp hQ hV hr hV0 hT hB hF hN hQmax hVmax hrmax hD hprofile hlam hcost hchi hg hE

#print axioms paired_grid_band_discrepancy

/-- Discrepancy for the initial resolution from rooted records and band localization. -/
theorem initial_grid_band_discrepancy {I : Type*} [Fintype I] [DecidableEq I]
    (n l v : ℕ) (S : Finset ((I → ℝ) × (Fin n → ℕ)))
    (G : I → Finset ((I → ℝ) × (Fin n → ℕ)))
    (chi z x : I → ℝ) (f : ℝ → ℝ) (N D : Fin n → ℕ) (L : Fin n → ℝ)
    (a c t A c0 d Q W V r V0 T p : ℝ)
    (ha : 0 < a) (hc : 0 < c) (ht : 0 < t)
    (hu1 : c*(1/256:ℝ)*t ≤ 1) (hmesh : (c*(1/256:ℝ)*t)*(2:ℝ)^l*(2:ℝ)^v ≤ 1)
    (hc0 : 0 < c0) (hd : 0 < d) (hA : 0 ≤ A)
    (hW : 1 ≤ W) (hp : 1 ≤ p) (hQ : 0 ≤ Q) (hV : 1 ≤ V)
    (hr : 0 ≤ r) (hV0 : 1 ≤ V0) (hT : 1 ≤ T)
    (hN : ∀ j, (N j:ℝ) ≤ A*(1/(c*(1/256:ℝ)*t)^2)/((c*(1/256:ℝ)*t)^(-a))^(2*j.val))
    (hQmax : Q ≤ 2*(1+2/(c*(1/256:ℝ)*t)^4))
    (hVmax : V ≤ V0/(c*(1/256:ℝ)*t)) (hrmax : r ≤ T/(c*(1/256:ℝ)*t))
    (hD : ∀ j, D j ≤ 2*∑ k : Fin n, if k.val ≤ j.val then
      ⌈1+(pairedConcreteStageBase a (c*(1/256:ℝ)*t)
        (c0/(d*((l:ℝ)+1)^2*((v:ℝ)+1)^2)) W p k.val)^
        (8*((16*(⌈2*(c*(1/256:ℝ)*t)^(-a)⌉₊:ℝ))^k.val*p)*(⌈2*(c*(1/256:ℝ)*t)^(-a)⌉₊:ℝ))⌉₊ else 0)
    (hprofile : ∀ j, (∑ k ∈ S, k.2 j) ≤ N j)
    (hL : ∀ j, 0 ≤ L j)
    (hU : ∀ j, L j ≤ Real.log (pairedDictionaryProduct n N Q W V r p*(2+(D j:ℝ))))
    (hne : ∀ k ∈ S, ∃ i, k.1 i ≠ 0)
    (hnz : ∀ k ∈ S, k.2 ≠ 0)
    (hroot : ∀ k ∈ S, ∀ i, k.1 i ≠ 0 → k ∈ G i)
    (hcolor : ∀ i, ∀ k ∈ G i, k.2 ≠ 0 →
      |∑ j, chi j*k.1 j| ≤ Real.sqrt (32*∑ j, (k.2 j:ℝ)*L j) *
        Real.sqrt (∑ j, (k.1 j)^2))
    (hdis : ∀ k ∈ S, ∀ m ∈ S, ∀ i, k.1 i ≠ 0 → m.1 i ≠ 0 → k = m)
    (hg : ∀ i, (∑ k ∈ S, k.1 i) = f (x i))
    (hf : ∀ q, f q ≠ 0 → t/2 ≤ |q| ∧ |q| ≤ 2*t)
    (hx : ∀ i, |x i-z i| ≤ t/4)
    (hbound : ∀ q, |f q| ≤ (2*t)^p) :
    let C := pairedDictionaryConstant n a A (max 1 (d/c0)) V0 T p
    let H := 1+Real.log (2+W)
    let K := 2*(n:ℝ)*A*C*(2+Real.log 2+1/a)*(c^(-1-a))^2
    let B := (256:ℝ)^2*(4:ℝ)^p*((2:ℝ)^p)^2
    let F := ∑ i ∈ univ.filter (fun i => t/4 ≤ |z i| ∧ |z i| ≤ 3*t), |z i|^p
    |∑ i, chi i*(f (x i))| ≤
      Real.sqrt (32*K*B*H)*(1/256:ℝ)^(-a)*t^(p/2-1-a)*Real.sqrt F := by
  classical
  intro C H K B F
  have hF : 0 ≤ F := sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hlam,hcost,hchi⟩ := paired_record_threshold S G chi L
    (fun j => Real.log (pairedDictionaryProduct n N Q W V r p*(2+(D j:ℝ))))
    hL hU hne hnz hroot hcolor
  have hE := initial_scaled_localized_energy S Prod.fst z x f p t hp0 ht hx hf hbound hdis hg
  exact paired_recursive_dyadic_discrepancy n l v S Prod.fst chi (fun i => f (x i))
    Prod.snd N D (fun k => Real.sqrt (32*∑ j, (k.2 j:ℝ)*L j))
    a c (1/256:ℝ) t A c0 d Q W V r V0 T B F p ha hc (by norm_num) ht hu1 hmesh hc0 hd hA
    hW hp hQ hV hr hV0 hT hB hF hN hQmax hVmax hrmax hD hprofile hlam hcost hchi hg hE

#print axioms initial_grid_band_discrepancy


/-- Normalize a common coloring by the square root of the uniform
multiplicity in the rooted profile weights. -/
theorem paired_normalize_coloring {I : Type*} [Fintype I] {n : ℕ}
    (chi b : I → ℝ) (nu : Fin n → ℕ) (L U : Fin n → ℝ) (m : ℝ)
    (hm : 0 < m) (hU : ∀ j, 0 ≤ U j) (hL : ∀ j, L j ≤ m*U j)
    (h : |∑ i, chi i*b i| ≤ Real.sqrt (32*∑ j, (nu j:ℝ)*L j) *
      Real.sqrt (∑ i, (b i)^2)) :
    |∑ i, (chi i/Real.sqrt m)*b i| ≤ Real.sqrt (32*∑ j, (nu j:ℝ)*U j) *
      Real.sqrt (∑ i, (b i)^2) := by
  have hcost : (∑ j, (nu j:ℝ)*L j) ≤ m*∑ j, (nu j:ℝ)*U j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    calc
      _ ≤ (nu j:ℝ)*(m*U j) := mul_le_mul_of_nonneg_left (hL j) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hsum : 0 ≤ ∑ j, (nu j:ℝ)*U j :=
    sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hU j))
  have hs : Real.sqrt (32*∑ j, (nu j:ℝ)*L j) ≤
      Real.sqrt m * Real.sqrt (32*∑ j, (nu j:ℝ)*U j) := by
    rw [← Real.sqrt_mul hm.le]
    apply Real.sqrt_le_sqrt
    linarith only [hcost, mul_nonneg hm.le hsum]
  have he : (∑ i, (chi i/Real.sqrt m)*b i) = (∑ i, chi i*b i)/Real.sqrt m := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  rw [he,abs_div,abs_of_pos (Real.sqrt_pos.2 hm)]
  apply (div_le_iff₀ (Real.sqrt_pos.2 hm)).2
  exact h.trans ((mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)).trans
    (by apply le_of_eq; ring))

/-- Restore the original weights after applying the normalized estimate. -/
theorem paired_restore_coloring {I : Type*} [Fintype I] (chi g : I → ℝ)
    (m B : ℝ) (hm : 0 < m) (h : |∑ i, (chi i/Real.sqrt m)*g i| ≤ B) :
    |∑ i, chi i*g i| ≤ Real.sqrt m * B := by
  have he : (∑ i, (chi i/Real.sqrt m)*g i) = (∑ i, chi i*g i)/Real.sqrt m := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  rw [he,abs_div,abs_of_pos (Real.sqrt_pos.2 hm)] at h
  rw [mul_comm]
  exact (div_le_iff₀ (Real.sqrt_pos.2 hm)).1 h

#print axioms paired_normalize_coloring
#print axioms paired_restore_coloring

theorem rooted_paired_grid_band_discrepancy {I : Type*} [Fintype I] [DecidableEq I]
    (n l v : ℕ) (S : Finset ((I → ℝ) × (Fin n → ℕ)))
    (G : I → Finset ((I → ℝ) × (Fin n → ℕ)))
    (chi z x y : I → ℝ) (f : ℝ → ℝ) (N D : Fin n → ℕ) (L U : Fin n → ℝ) (m : ℝ)
    (a c tau t A c0 d Q W V r V0 T p lip J : ℝ)
    (ha : 0 < a) (hc : 0 < c) (htau : 0 < tau) (ht : 0 < t)
    (hu1 : c*tau*t ≤ 1) (hmesh : (c*tau*t)*(2:ℝ)^l*(2:ℝ)^v ≤ 1)
    (hc0 : 0 < c0) (hd : 0 < d) (hA : 0 ≤ A)
    (hW : 1 ≤ W) (hp : 1 ≤ p) (hQ : 0 ≤ Q) (hV : 1 ≤ V)
    (hr : 0 ≤ r) (hV0 : 1 ≤ V0) (hT : 1 ≤ T)
    (hN : ∀ j, (N j:ℝ) ≤ A*(1/(c*tau*t)^2)/((c*tau*t)^(-a))^(2*j.val))
    (hQmax : Q ≤ 2*(1+2/(c*tau*t)^4))
    (hVmax : V ≤ V0/(c*tau*t)) (hrmax : r ≤ T/(c*tau*t))
    (hD : ∀ j, D j ≤ 2*∑ k : Fin n, if k.val ≤ j.val then
      ⌈1+(pairedConcreteStageBase a (c*tau*t)
        (c0/(d*((l:ℝ)+1)^2*((v:ℝ)+1)^2)) W p k.val)^
        (8*((16*(⌈2*(c*tau*t)^(-a)⌉₊:ℝ))^k.val*p)*(⌈2*(c*tau*t)^(-a)⌉₊:ℝ))⌉₊ else 0)
    (hprofile : ∀ j, (∑ k ∈ S, k.2 j) ≤ N j)
    (hm : 0 < m) (hU0 : ∀ j, 0 ≤ U j) (hL : ∀ j, L j ≤ m*U j)
    (hU : ∀ j, U j ≤ Real.log (pairedDictionaryProduct n N Q W V r p*(2+(D j:ℝ))))
    (hne : ∀ k ∈ S, ∃ i, k.1 i ≠ 0)
    (hnz : ∀ k ∈ S, k.2 ≠ 0)
    (hroot : ∀ k ∈ S, ∀ i, k.1 i ≠ 0 → k ∈ G i)
    (hcolor : ∀ i, ∀ k ∈ G i, k.2 ≠ 0 →
      |∑ j, chi j*k.1 j| ≤ Real.sqrt (32*∑ j, (k.2 j:ℝ)*L j) *
        Real.sqrt (∑ j, (k.1 j)^2))
    (hdis : ∀ k ∈ S, ∀ m ∈ S, ∀ i, k.1 i ≠ 0 → m.1 i ≠ 0 → k = m)
    (hg : ∀ i, (∑ k ∈ S, k.1 i) = f (x i)-f (y i))
    (hf : ∀ q, f q ≠ 0 → t/2 ≤ |q| ∧ |q| ≤ 2*t)
    (hlip : 0 ≤ lip) (hJ : 0 ≤ J) (hsmall : 2*tau*t ≤ t/4)
    (hx : ∀ i, |x i-z i| ≤ tau*t) (hy : ∀ i, |y i-z i| ≤ 2*tau*t)
    (hLip : ∀ q e, |f q-f e| ≤ lip*|q-e|) (hlipJ : lip ≤ J*t^(p-1)) :
    let C := pairedDictionaryConstant n a A (max 1 (d/c0)) V0 T p
    let H := 1+Real.log (2+W)
    let K := 2*(n:ℝ)*A*C*(2+Real.log 2+1/a)*(c^(-1-a))^2
    let B := 9*J^2*(4:ℝ)^p
    let F := ∑ i ∈ univ.filter (fun i => t/4 ≤ |z i| ∧ |z i| ≤ 3*t), |z i|^p
    |∑ i, chi i*(f (x i)-f (y i))| ≤
      Real.sqrt m * (Real.sqrt (32*K*B*H)*tau^(-a)*t^(p/2-1-a)*Real.sqrt F) := by
  intro C H K B F
  apply paired_restore_coloring chi (fun i => f (x i)-f (y i)) m _ hm
  exact paired_grid_band_discrepancy n l v S G (fun i => chi i/Real.sqrt m)
    z x y f N D U a c tau t A c0 d Q W V r V0 T p lip J ha hc htau ht hu1 hmesh hc0 hd hA
    hW hp hQ hV hr hV0 hT hN hQmax hVmax hrmax hD hprofile hU0 hU hne hnz hroot
    (fun i k hk hn => paired_normalize_coloring chi k.1 k.2 L U m hm hU0 hL
      (hcolor i k hk hn)) hdis hg hf hlip hJ hsmall hx hy hLip hlipJ

#print axioms rooted_paired_grid_band_discrepancy

theorem rooted_initial_grid_band_discrepancy {I : Type*} [Fintype I] [DecidableEq I]
    (n l v : ℕ) (S : Finset ((I → ℝ) × (Fin n → ℕ)))
    (G : I → Finset ((I → ℝ) × (Fin n → ℕ)))
    (chi z x : I → ℝ) (f : ℝ → ℝ) (N D : Fin n → ℕ) (L U : Fin n → ℝ) (m : ℝ)
    (a c t A c0 d Q W V r V0 T p : ℝ)
    (ha : 0 < a) (hc : 0 < c) (ht : 0 < t)
    (hu1 : c*(1/256:ℝ)*t ≤ 1) (hmesh : (c*(1/256:ℝ)*t)*(2:ℝ)^l*(2:ℝ)^v ≤ 1)
    (hc0 : 0 < c0) (hd : 0 < d) (hA : 0 ≤ A)
    (hW : 1 ≤ W) (hp : 1 ≤ p) (hQ : 0 ≤ Q) (hV : 1 ≤ V)
    (hr : 0 ≤ r) (hV0 : 1 ≤ V0) (hT : 1 ≤ T)
    (hN : ∀ j, (N j:ℝ) ≤ A*(1/(c*(1/256:ℝ)*t)^2)/((c*(1/256:ℝ)*t)^(-a))^(2*j.val))
    (hQmax : Q ≤ 2*(1+2/(c*(1/256:ℝ)*t)^4))
    (hVmax : V ≤ V0/(c*(1/256:ℝ)*t)) (hrmax : r ≤ T/(c*(1/256:ℝ)*t))
    (hD : ∀ j, D j ≤ 2*∑ k : Fin n, if k.val ≤ j.val then
      ⌈1+(pairedConcreteStageBase a (c*(1/256:ℝ)*t)
        (c0/(d*((l:ℝ)+1)^2*((v:ℝ)+1)^2)) W p k.val)^
        (8*((16*(⌈2*(c*(1/256:ℝ)*t)^(-a)⌉₊:ℝ))^k.val*p)*(⌈2*(c*(1/256:ℝ)*t)^(-a)⌉₊:ℝ))⌉₊ else 0)
    (hprofile : ∀ j, (∑ k ∈ S, k.2 j) ≤ N j)
    (hm : 0 < m) (hU0 : ∀ j, 0 ≤ U j) (hL : ∀ j, L j ≤ m*U j)
    (hU : ∀ j, U j ≤ Real.log (pairedDictionaryProduct n N Q W V r p*(2+(D j:ℝ))))
    (hne : ∀ k ∈ S, ∃ i, k.1 i ≠ 0)
    (hnz : ∀ k ∈ S, k.2 ≠ 0)
    (hroot : ∀ k ∈ S, ∀ i, k.1 i ≠ 0 → k ∈ G i)
    (hcolor : ∀ i, ∀ k ∈ G i, k.2 ≠ 0 →
      |∑ j, chi j*k.1 j| ≤ Real.sqrt (32*∑ j, (k.2 j:ℝ)*L j) *
        Real.sqrt (∑ j, (k.1 j)^2))
    (hdis : ∀ k ∈ S, ∀ m ∈ S, ∀ i, k.1 i ≠ 0 → m.1 i ≠ 0 → k = m)
    (hg : ∀ i, (∑ k ∈ S, k.1 i) = f (x i))
    (hf : ∀ q, f q ≠ 0 → t/2 ≤ |q| ∧ |q| ≤ 2*t)
    (hx : ∀ i, |x i-z i| ≤ t/4)
    (hbound : ∀ q, |f q| ≤ (2*t)^p) :
    let C := pairedDictionaryConstant n a A (max 1 (d/c0)) V0 T p
    let H := 1+Real.log (2+W)
    let K := 2*(n:ℝ)*A*C*(2+Real.log 2+1/a)*(c^(-1-a))^2
    let B := (256:ℝ)^2*(4:ℝ)^p*((2:ℝ)^p)^2
    let F := ∑ i ∈ univ.filter (fun i => t/4 ≤ |z i| ∧ |z i| ≤ 3*t), |z i|^p
    |∑ i, chi i*(f (x i))| ≤
      Real.sqrt m * (Real.sqrt (32*K*B*H)*(1/256:ℝ)^(-a)*t^(p/2-1-a)*Real.sqrt F) := by
  intro C H K B F
  apply paired_restore_coloring chi (fun i => f (x i)) m _ hm
  exact initial_grid_band_discrepancy n l v S G (fun i => chi i/Real.sqrt m)
    z x f N D U a c t A c0 d Q W V r V0 T p ha hc ht hu1 hmesh hc0 hd hA
    hW hp hQ hV hr hV0 hT hN hQmax hVmax hrmax hD hprofile hU0 hU hne hnz hroot
    (fun i k hk hn => paired_normalize_coloring chi k.1 k.2 L U m hm hU0 hL
      (hcolor i k hk hn)) hdis hg hf hx hbound

#print axioms rooted_initial_grid_band_discrepancy


/-- Each address factor is bounded by the full dictionary product. -/
theorem paired_address_factors (V K Q B D : ℝ)
    (hv : 1 ≤ V) (hk : 0 ≤ K) (hq : 0 ≤ Q) (hb : 0 ≤ B) (hd : 0 ≤ D) :
    let P := V*(2+K)*(2+Q)*(2+B)*(2+D)
    2 ≤ P ∧ V ≤ P ∧ 2+K ≤ P ∧ 2+Q ≤ P ∧ 2+B ≤ P ∧ 2+D ≤ P := by
  intro P
  have step (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
      x ≤ x*y ∧ y ≤ x*y ∧ 1 ≤ x*y := by
    constructor
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hy (zero_le_one.trans hx)
    constructor
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (zero_le_one.trans hy)
    · exact one_le_mul_of_one_le_of_one_le hx hy
  obtain ⟨v,k,h1⟩ := step V (2+K) hv (by linarith only [hk])
  obtain ⟨a,q,h2⟩ := step _ (2+Q) h1 (by linarith only [hq])
  obtain ⟨b,e,h3⟩ := step _ (2+B) h2 (by linarith only [hb])
  obtain ⟨c,d,_⟩ := step _ (2+D) h3 (by linarith only [hd])
  have h := a.trans (b.trans c)
  exact ⟨(show 2 ≤ 2+D by linarith only [hd]).trans d,v.trans h,k.trans h,
    q.trans (b.trans c),e.trans c,d⟩

/-- Bound the refined column charge, including the rounded support cap,
by a fixed multiple of one logarithmic dictionary charge. -/
theorem paired_refined_address_log (P K D B u : ℝ)
    (hp : 2 ≤ P) (hk : 0 ≤ K) (hd : 0 ≤ D) (hb : 0 ≤ B) (hu : 0 < u)
    (hK : K+1 ≤ P) (hD : D+1 ≤ P) (hB : 2+B ≤ P) (hq : 1+2/u^4 ≤ P) :
    Real.log 2 + 2*Real.log (K+1) + Real.log (D+1) +
      Real.log ((⌈B⌉₊:ℝ)+1) + Real.log (1+2/u^4) ≤ 6*Real.log P := by
  have hceil : (⌈B⌉₊:ℝ) < B+1 := Nat.ceil_lt_add_one hb
  have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 2) hp
  have h2 := Real.log_le_log (by positivity) hK
  have h3 := Real.log_le_log (by positivity) hD
  have h4 := Real.log_le_log (show 0 < (⌈B⌉₊:ℝ)+1 by positivity)
    (show (⌈B⌉₊:ℝ)+1 ≤ P by linarith only [hceil,hB])
  have h5 := Real.log_le_log (by positivity) hq
  linarith only [h1,h2,h3,h4,h5]

/-- The two clipped column families and the merge address share a
single logarithmic charge. The final maximum includes grid discard. -/
theorem paired_rooted_weight_bound (n : ℕ) (P X Y K B w : ℝ)
    (hp : 2 ≤ P) (hx : X ≤ 6*Real.log P) (hy : Y ≤ 6*Real.log P)
    (hk : 0 ≤ K) (hb : 0 ≤ B) (hK : K+1 ≤ P) (hB : B+1 ≤ 2*P)
    (hw : 0 < w) (hwmax : 1/w ≤ P^2) :
    max (2*max (max ((2:ℝ)^n*X) ((2:ℝ)^n*Y))
      (Real.log (2*(1+K*(B+1))))) (-Real.log w) ≤
      (12*(2:ℝ)^n)*Real.log P := by
  have hp0 : 0 < P := by linarith only [hp]
  have hlog := Real.log_nonneg (show 1 ≤ P by linarith only [hp])
  have hn : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hnlog := mul_le_mul_of_nonneg_right hn hlog
  have hmerge : 2*(1+K*(B+1)) ≤ P^4 := by
    have h1 := mul_le_mul_of_nonneg_left hB hk
    have h2 := mul_le_mul_of_nonneg_right hK hp0.le
    have h3 := mul_le_mul_of_nonneg_right (show 4 ≤ P^2 by nlinarith only [hp]) (sq_nonneg P)
    nlinarith only [h1,h2,h3,hp]
  have hm := Real.log_le_log (by positivity) hmerge
  have hw' := Real.log_le_log (by positivity) hwmax
  rw [Real.log_pow] at hm
  rw [one_div,Real.log_inv,Real.log_pow] at hw'
  push_cast at hm hw'
  apply max_le
  · have hxy : max ((2:ℝ)^n*X) ((2:ℝ)^n*Y) ≤ (2:ℝ)^n*(6*Real.log P) :=
      max_le (mul_le_mul_of_nonneg_left hx (by positivity))
        (mul_le_mul_of_nonneg_left hy (by positivity))
    have hz := max_le hxy (show Real.log (2*(1+K*(B+1))) ≤
        (2:ℝ)^n*(6*Real.log P) by nlinarith only [hm,hnlog,hlog])
    nlinarith only [hz]
  · nlinarith only [hw',hnlog,hlog]

#print axioms paired_address_factors
#print axioms paired_refined_address_log
#print axioms paired_rooted_weight_bound


/-- A common bound for both refined column charges and their paired
grid weight, including the ceiling and the discard term. -/
theorem paired_grid_weight_from_caps (n : ℕ) (N D : Fin n → ℕ) (j : Fin n)
    (Q W V r p X Y B w : ℝ)
    (hV : 1 ≤ V) (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hr : 0 ≤ r)
    (hB : 0 ≤ B) (hcap : B ≤ 2*(1+W*r^p))
    (hw : 0 < w) (hdiscard : 1/w ≤ V^2)
    (hcols : ∀ Z ∈ ({X,Y} : Set ℝ), ∃ k d b u : ℝ,
      0 ≤ k ∧ 0 ≤ d ∧ 0 ≤ b ∧ 0 < u ∧
      k ≤ (∑ i, (N i:ℝ)) ∧ d ≤ (D j:ℝ) ∧ b ≤ W*r^p ∧ 1+2/u^4 ≤ 2+Q ∧
      Z ≤ Real.log 2 + 2*Real.log (k+1) + Real.log (d+1) +
        Real.log ((⌈b⌉₊:ℝ)+1) + Real.log (1+2/u^4)) :
    let K := ∑ i, (N i:ℝ)
    let P := pairedDictionaryProduct n N Q W V r p*(2+(D j:ℝ))
    0 ≤ Real.log P ∧
    max (2*max (max ((2:ℝ)^n*X) ((2:ℝ)^n*Y))
      (Real.log (2*(1+K*(B+1))))) (-Real.log w) ≤
      (12*(2:ℝ)^n)*Real.log P := by
  intro K P
  have hk : 0 ≤ K := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hb : 0 ≤ W*r^p := mul_nonneg hW (Real.rpow_nonneg hr _)
  obtain ⟨hp,hv,hk',hq',hb',hd'⟩ := paired_address_factors V K Q (W*r^p) (D j:ℝ)
    hV hk hQ hb (Nat.cast_nonneg _)
  have hp' : 2 ≤ P := hp
  have hk'' : 2+K ≤ P := hk'
  have hb'' : 2+W*r^p ≤ P := hb'
  have hd'' : 2+(D j:ℝ) ≤ P := hd'
  have hcol (Z : ℝ) (hz : Z ∈ ({X,Y} : Set ℝ)) : Z ≤ 6*Real.log P := by
    obtain ⟨k,d,b,u,k0,d0,b0,u0,k1,d1,b1,q1,h⟩ := hcols Z hz
    change k ≤ K at k1
    exact h.trans (paired_refined_address_log P k d b u hp' k0 d0 b0 u0
      (by linarith only [k1,hk'']) (by linarith only [d1,hd''])
      (by linarith only [b1,hb'']) (q1.trans hq'))
  exact ⟨Real.log_nonneg (by linarith only [hp']),
    paired_rooted_weight_bound n P X Y K B w hp' (hcol X (by simp)) (hcol Y (by simp))
      hk hB (by linarith only [hk'']) (by linarith only [hcap,hb'']) hw
      (hdiscard.trans (pow_le_pow_left₀ (zero_le_one.trans hV) hv 2))⟩

#print axioms paired_grid_weight_from_caps


section ConcreteColumns
variable {n : ℕ}

def reverseColumnIndex (hn : 0 < n) (k : ℕ) : Fin n :=
  ⟨n-1-k, by omega⟩

noncomputable def reverseMergeCap (hn : 0 < n) (N D : Fin n → ℕ)
    (B : ℝ) (k : ℕ) : ℕ :=
  D (reverseColumnIndex hn k) + ⌈B⌉₊ +
    ∑ r ∈ (range n).filter (fun r => k ≤ r),
      N (reverseColumnIndex hn r)*D (reverseColumnIndex hn r)

noncomputable def refinedColumnWeight (hn : 0 < n) (u B : ℝ)
    (N D : Fin n → ℕ) (j : Fin n) : ℝ :=
  max (Real.log (max 1 ((D j:ℝ)*(1+2/u^4))))
    (Real.log (2*(1+((∑ t, N t : ℕ):ℝ)*
      ((reverseMergeCap hn N D B (n-1-j.val):ℝ)+1))))

theorem reverse_entry_cap_le (hn : 0 < n) (N D : Fin n → ℕ)
    (B : ℝ) (hD : ∀ i j, i.val ≤ j.val → D i ≤ D j) (j : Fin n) :
    reverseMergeCap hn N D B (n-1-j.val) ≤ D j + ⌈B⌉₊ + (∑ t, N t)*D j := by
  classical
  let idx := reverseColumnIndex hn
  let k := n-1-j.val
  let T := (range n).filter (fun r => k ≤ r)
  have heq : idx k = j := by
    apply Fin.ext
    dsimp [idx,k,reverseColumnIndex]
    omega
  have hsum : (∑ r ∈ range n, N (idx r)) = ∑ t : Fin n, N t := by
    let f : ℕ → ℕ := fun r => if hr : r < n then N ⟨r,hr⟩ else 0
    calc
      _ = ∑ r ∈ range n, f (n-1-r) := by
        apply sum_congr rfl
        intro r hr
        have hlt : n-1-r < n := by omega
        simp [f,idx,reverseColumnIndex,hlt]
      _ = ∑ r ∈ range n, f r := by rw [sum_range_reflect]
      _ = _ := by
        rw [← Fin.sum_univ_eq_sum_range f]
        apply sum_congr rfl
        intro t _
        simp [f,t.isLt]
  have hterm (r : ℕ) (hr : r ∈ T) : D (idx r) ≤ D j := by
    apply hD
    have hrk := (mem_filter.mp hr).2
    dsimp [idx,reverseColumnIndex]
    dsimp [k] at hrk
    omega
  have hsum' : (∑ r ∈ T, N (idx r)*D (idx r)) ≤ (∑ t, N t)*D j := by
    calc
      _ ≤ ∑ r ∈ T, N (idx r)*D j :=
        sum_le_sum (fun r hr => Nat.mul_le_mul_left _ (hterm r hr))
      _ ≤ ∑ r ∈ range n, N (idx r)*D j :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [← sum_mul,hsum]
  change D (idx k)+⌈B⌉₊+∑ r ∈ T, N (idx r)*D (idx r) ≤ _
  rw [heq]
  exact Nat.add_le_add_left hsum' _

/-- Each refined weight is bounded by the logarithms of the total
list length, its own degree, the retained-moment cap and the
coefficient alphabet. In particular no deepest-layer degree appears. -/
theorem refined_column_weight_log_bound
    (hn : 0 < n) (u B : ℝ) (hu : 0 < u) (N D : Fin n → ℕ)
    (hD : ∀ i j, i.val ≤ j.val → D i ≤ D j) (j : Fin n) :
    let K := ∑ t, N t
    refinedColumnWeight hn u B N D j ≤
      Real.log 2 + 2*Real.log ((K:ℝ)+1) + Real.log ((D j:ℝ)+1) +
        Real.log ((⌈B⌉₊:ℝ)+1) + Real.log (1+2/u^4) := by
  classical
  intro K
  let A : ℝ := (K:ℝ)+1
  let d : ℝ := (D j:ℝ)+1
  let b : ℝ := (⌈B⌉₊:ℝ)+1
  let q : ℝ := 1+2/u^4
  let C : ℝ := (reverseMergeCap hn N D B (n-1-j.val):ℝ)+1
  have hA : 1 ≤ A := by dsimp [A]; linarith only [show 0 ≤ (K:ℝ) by positivity]
  have hd : 1 ≤ d := by dsimp [d]; linarith only [show 0 ≤ (D j:ℝ) by positivity]
  have hb : 1 ≤ b := by dsimp [b]; linarith only [show 0 ≤ (⌈B⌉₊:ℝ) by positivity]
  have hq : 1 ≤ q := by
    dsimp [q]
    have h : 0 ≤ 2/u^4 := div_nonneg (by norm_num) (pow_nonneg hu.le 4)
    linarith only [h]
  have ha0 : 0 < A := zero_lt_one.trans_le hA
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hc : C ≤ (D j:ℝ)+(⌈B⌉₊:ℝ)+(K:ℝ)*(D j:ℝ)+1 := by
    have hn' := reverse_entry_cap_le hn N D B hD j
    have hr : (reverseMergeCap hn N D B (n-1-j.val):ℝ) ≤
        (D j:ℝ)+(⌈B⌉₊:ℝ)+(K:ℝ)*(D j:ℝ) := by exact_mod_cast hn'
    exact add_le_add_right hr 1
  have hdb : 1+(D j:ℝ)+(⌈B⌉₊:ℝ) ≤ d*b := by
    dsimp [d,b]
    nlinarith only [show 0 ≤ (D j:ℝ)*(⌈B⌉₊:ℝ) by positivity]
  have hdB : (D j:ℝ) ≤ d*b := by
    linarith only [hdb,show 0 ≤ (⌈B⌉₊:ℝ) by positivity]
  have hC : C ≤ A*d*b := by
    have hprod := mul_le_mul_of_nonneg_left hdB (Nat.cast_nonneg K : 0 ≤ (K:ℝ))
    calc
      C ≤ (D j:ℝ)+(⌈B⌉₊:ℝ)+(K:ℝ)*(D j:ℝ)+1 := hc
      _ ≤ d*b+(K:ℝ)*(d*b) := by linarith only [hprod,hdb]
      _ = A*d*b := by dsimp [A]; ring
  have h1db : 1 ≤ A*d*b := by
    have h1 : 1 ≤ A*d := by
      simpa only [one_mul] using (mul_le_mul hA hd zero_le_one (zero_le_one.trans hA))
    simpa only [one_mul] using (mul_le_mul h1 hb zero_le_one (zero_le_one.trans h1))
  have hcharge : 2*(1+(K:ℝ)*C) ≤ 2*(A*(A*d*b)) := by
    have hprod := mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg K : 0 ≤ (K:ℝ))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ 1+(K:ℝ)*(A*d*b) := add_le_add_left hprod _
      _ ≤ A*d*b+(K:ℝ)*(A*d*b) := add_le_add_right h1db _
      _ = _ := by dsimp [A]; ring
  have hlog : Real.log (2*(A*(A*d*b))) =
      Real.log 2+2*Real.log A+Real.log d+Real.log b := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero ha0.ne' (mul_ne_zero (mul_ne_zero ha0.ne' hd0.ne') hb0.ne'))]
    rw [Real.log_mul ha0.ne' (mul_ne_zero (mul_ne_zero ha0.ne' hd0.ne') hb0.ne')]
    rw [Real.log_mul (mul_ne_zero ha0.ne' hd0.ne') hb0.ne',Real.log_mul ha0.ne' hd0.ne']
    ring
  have hchargeLog : Real.log (2*(1+(K:ℝ)*C)) ≤
      Real.log 2+2*Real.log A+Real.log d+Real.log b := by
    rw [← hlog]
    exact Real.log_le_log (by dsimp [C]; positivity) hcharge
  have hqprod : max 1 ((D j:ℝ)*q) ≤ d*q := by
    apply max_le
    · calc
        (1:ℝ) = 1*1 := by ring
        _ ≤ d*q := mul_le_mul hd hq zero_le_one (zero_le_one.trans hd)
    · exact mul_le_mul_of_nonneg_right (by dsimp [d]; linarith) hq0.le
  have halpha : Real.log (max 1 ((D j:ℝ)*q)) ≤ Real.log d+Real.log q := by
    rw [← Real.log_mul hd0.ne' hq0.ne']
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hqprod
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlA := Real.log_nonneg hA
  have hlb := Real.log_nonneg hb
  have hlq := Real.log_nonneg hq
  change max (Real.log (max 1 ((D j:ℝ)*q))) (Real.log (2*(1+(K:ℝ)*C))) ≤
    Real.log 2+2*Real.log A+Real.log d+Real.log b+Real.log q
  exact max_le (by linarith only [halpha,hl2,hlA,hlb]) (by linarith only [hchargeLog,hlq])


/-- The actual pair of reversed column weights with the combined
length, degree and support caps. -/
theorem grid_weight_two_columns (hn : 0 < n) (N₁ N₂ D₁ D₂ : Fin n → ℕ)
    (u v b e Q W V r p w : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hd : ∀ i j, i.val ≤ j.val → D₁ i ≤ D₁ j)
    (he : ∀ i j, i.val ≤ j.val → D₂ i ≤ D₂ j)
    (hb : 0 ≤ b) (hf : 0 ≤ e) (hb' : b ≤ W*r^p) (hf' : e ≤ W*r^p)
    (hV : 1 ≤ V) (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hr : 0 ≤ r)
    (hq : 1+2/u^4 ≤ 2+Q) (hq' : 1+2/v^4 ≤ 2+Q)
    (hw : 0 < w) (hw' : 1/w ≤ V^2) (j : Fin n) :
    let N := fun i => N₁ i + N₂ i
    let D := fun i => D₁ i + D₂ i
    let K := ∑ i, (N i:ℝ)
    let B := (⌈b⌉₊:ℝ)+(⌈e⌉₊:ℝ)
    let P := pairedDictionaryProduct n N Q W V r p*(2+(D j:ℝ))
    let X := refinedColumnWeight hn u b N₁ D₁ j
    let Y := refinedColumnWeight hn v e N₂ D₂ j
    0 ≤ Real.log P ∧
    max (2*max (max ((2:ℝ)^n*X) ((2:ℝ)^n*Y))
      (Real.log (2*(1+K*(B+1))))) (-Real.log w) ≤
      (12*(2:ℝ)^n)*Real.log P := by
  intro N D K B P X Y
  have hcap : B ≤ 2*(1+W*r^p) := by
    have h1 : (⌈b⌉₊:ℝ) < b+1 := Nat.ceil_lt_add_one hb
    have h2 : (⌈e⌉₊:ℝ) < e+1 := Nat.ceil_lt_add_one hf
    dsimp [B]; linarith only [h1,h2,hb',hf']
  refine paired_grid_weight_from_caps n N D j Q W V r p X Y B w
    hV hQ hW hr (by dsimp [B]; positivity) hcap hw hw' ?_
  intro Z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with h | h
  · subst Z
    refine ⟨((∑ i, N₁ i : ℕ):ℝ), (D₁ j:ℝ), b, u, by positivity, by positivity,
      hb,hu,?_,?_,hb',hq,refined_column_weight_log_bound hn u b hu N₁ D₁ hd j⟩
    · rw [Nat.cast_sum]
      exact sum_le_sum (fun i _ => Nat.cast_le.mpr (Nat.le_add_right _ _))
    · exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  · subst Z
    refine ⟨((∑ i, N₂ i : ℕ):ℝ), (D₂ j:ℝ), e, v, by positivity, by positivity,
      hf,hv,?_,?_,hf',hq',refined_column_weight_log_bound hn v e hv N₂ D₂ he j⟩
    · rw [Nat.cast_sum]
      exact sum_le_sum (fun i _ => Nat.cast_le.mpr (Nat.le_add_left _ _))
    · exact Nat.cast_le.mpr (Nat.le_add_left _ _)

#print axioms reverse_entry_cap_le
#print axioms refined_column_weight_log_bound
#print axioms grid_weight_two_columns

end ConcreteColumns


noncomputable def pairedColumnCharge {n : ℕ} (hn : 0 < n)
    (N₁ N₂ D₁ D₂ : Fin n → ℕ) (u v b e w : ℝ) (j : Fin n) : ℝ :=
  let K := ∑ i, ((N₁ i + N₂ i:ℕ):ℝ)
  let B := (⌈b⌉₊:ℝ)+(⌈e⌉₊:ℝ)
  let X := refinedColumnWeight hn u b N₁ D₁ j
  let Y := refinedColumnWeight hn v e N₂ D₂ j
  max (2*max (max ((2:ℝ)^n*X) ((2:ℝ)^n*Y))
    (Real.log (2*(1+K*(B+1))))) (-Real.log w)

/-- Apply the common coloring at its actual paired column threshold. -/
theorem two_column_grid_band_discrepancy {I : Type*} [Fintype I] [DecidableEq I]
    (n l v : ℕ) (S : Finset ((I → ℝ) × (Fin n → ℕ)))
    (G : I → Finset ((I → ℝ) × (Fin n → ℕ)))
    (chi z x y : I → ℝ) (f : ℝ → ℝ) (N₁ N₂ D₁ D₂ : Fin n → ℕ)
    (hn : 0 < n) (u₁ u₂ b e w : ℝ)
    (a c tau t A c0 d Q W V r V0 T p lip J : ℝ)
    (ha : 0 < a) (hc : 0 < c) (htau : 0 < tau) (ht : 0 < t)
    (hu1 : c*tau*t ≤ 1) (hmesh : (c*tau*t)*(2:ℝ)^l*(2:ℝ)^v ≤ 1)
    (hc0 : 0 < c0) (hd : 0 < d) (hA : 0 ≤ A)
    (hW : 1 ≤ W) (hp : 1 ≤ p) (hQ : 0 ≤ Q) (hV : 1 ≤ V)
    (hr : 0 ≤ r) (hV0 : 1 ≤ V0) (hT : 1 ≤ T)
    (hN : ∀ j, ((N₁ j + N₂ j : ℕ):ℝ) ≤ A*(1/(c*tau*t)^2)/((c*tau*t)^(-a))^(2*j.val))
    (hQmax : Q ≤ 2*(1+2/(c*tau*t)^4))
    (hVmax : V ≤ V0/(c*tau*t)) (hrmax : r ≤ T/(c*tau*t))
    (hD : ∀ j, (D₁ j + D₂ j) ≤ 2*∑ k : Fin n, if k.val ≤ j.val then
      ⌈1+(pairedConcreteStageBase a (c*tau*t)
        (c0/(d*((l:ℝ)+1)^2*((v:ℝ)+1)^2)) W p k.val)^
        (8*((16*(⌈2*(c*tau*t)^(-a)⌉₊:ℝ))^k.val*p)*(⌈2*(c*tau*t)^(-a)⌉₊:ℝ))⌉₊ else 0)
    (hprofile : ∀ j, (∑ k ∈ S, k.2 j) ≤ (N₁ j + N₂ j))
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hd₁ : ∀ i j, i.val ≤ j.val → D₁ i ≤ D₁ j)
    (hd₂ : ∀ i j, i.val ≤ j.val → D₂ i ≤ D₂ j)
    (hb : 0 ≤ b) (he : 0 ≤ e) (hb' : b ≤ W*r^p) (he' : e ≤ W*r^p)
    (hq₁ : 1+2/u₁^4 ≤ 2+Q) (hq₂ : 1+2/u₂^4 ≤ 2+Q)
    (hw : 0 < w) (hw' : 1/w ≤ V^2)
    (hne : ∀ k ∈ S, ∃ i, k.1 i ≠ 0)
    (hnz : ∀ k ∈ S, k.2 ≠ 0)
    (hroot : ∀ k ∈ S, ∀ i, k.1 i ≠ 0 → k ∈ G i)
    (hcolor : ∀ i, ∀ k ∈ G i, k.2 ≠ 0 →
      |∑ j, chi j*k.1 j| ≤ Real.sqrt (32*∑ j, (k.2 j:ℝ)*pairedColumnCharge hn N₁ N₂ D₁ D₂ u₁ u₂ b e w j) *
        Real.sqrt (∑ j, (k.1 j)^2))
    (hdis : ∀ k ∈ S, ∀ m ∈ S, ∀ i, k.1 i ≠ 0 → m.1 i ≠ 0 → k = m)
    (hg : ∀ i, (∑ k ∈ S, k.1 i) = f (x i)-f (y i))
    (hf : ∀ q, f q ≠ 0 → t/2 ≤ |q| ∧ |q| ≤ 2*t)
    (hlip : 0 ≤ lip) (hJ : 0 ≤ J) (hsmall : 2*tau*t ≤ t/4)
    (hx : ∀ i, |x i-z i| ≤ tau*t) (hy : ∀ i, |y i-z i| ≤ 2*tau*t)
    (hLip : ∀ q e, |f q-f e| ≤ lip*|q-e|) (hlipJ : lip ≤ J*t^(p-1)) :
    let C := pairedDictionaryConstant n a A (max 1 (d/c0)) V0 T p
    let H := 1+Real.log (2+W)
    let K := 2*(n:ℝ)*A*C*(2+Real.log 2+1/a)*(c^(-1-a))^2
    let B := 9*J^2*(4:ℝ)^p
    let F := ∑ i ∈ univ.filter (fun i => t/4 ≤ |z i| ∧ |z i| ≤ 3*t), |z i|^p
    |∑ i, chi i*(f (x i)-f (y i))| ≤
      Real.sqrt (12*(2:ℝ)^n) * (Real.sqrt (32*K*B*H)*tau^(-a)*t^(p/2-1-a)*Real.sqrt F) := by
  intro C H K B F
  let N := fun i => N₁ i + N₂ i
  let D := fun i => D₁ i + D₂ i
  let L := pairedColumnCharge hn N₁ N₂ D₁ D₂ u₁ u₂ b e w
  let U := fun j => Real.log (pairedDictionaryProduct n N Q W V r p*(2+(D j:ℝ)))
  have h (j : Fin n) : 0 ≤ U j ∧ L j ≤ (12*(2:ℝ)^n)*U j :=
    grid_weight_two_columns hn N₁ N₂ D₁ D₂ u₁ u₂ b e Q W V r p w hu₁ hu₂ hd₁ hd₂
      hb he hb' he' hV hQ (zero_le_one.trans hW) hr hq₁ hq₂ hw hw' j
  exact rooted_paired_grid_band_discrepancy n l v S G chi z x y f N D L U
    (12*(2:ℝ)^n) a c tau t A c0 d Q W V r V0 T p lip J ha hc htau ht hu1 hmesh hc0 hd hA
    hW hp hQ hV hr hV0 hT hN hQmax hVmax hrmax hD hprofile (by positivity)
    (fun j => (h j).1) (fun j => (h j).2) (fun _ => le_rfl)
    hne hnz hroot hcolor hdis hg hf hlip hJ hsmall hx hy hLip hlipJ

#print axioms two_column_grid_band_discrepancy


noncomputable def roundedLayerLength (a u : ℝ) (j : ℕ) : ℕ :=
  ⌈(pairedLayerRadius a u j)^2/u^2⌉₊

theorem rounded_length_at_finer_mesh (a u v : ℝ) (j : ℕ)
    (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) (hj : a*(j:ℝ) ≤ 1) :
    (roundedLayerLength a v j:ℝ) ≤ 2*(1/u^2)/(u^(-a))^(2*j) := by
  have hv0 := hu.trans_le huv
  let z := a*(j:ℝ)-1
  have hz : z ≤ 0 := sub_nonpos.mpr hj
  have hratio (x : ℝ) (hx : 0 < x) :
      (pairedLayerRadius a x j)^2/x^2 = (x^z)^2 := by
    dsimp [pairedLayerRadius,z]
    rw [Real.rpow_sub hx, Real.rpow_one, div_pow]
  have h1 : 1 ≤ v^z := (Real.rpow_zero v).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge hv0 hv hz)
  have h2 : v^z ≤ u^z := Real.rpow_le_rpow_of_nonpos hu huv hz
  have h3 := pow_le_pow_left₀ (zero_le_one.trans h1) h2 2
  have h4 : 1 ≤ (v^z)^2 := one_le_pow₀ h1
  have hr : (u^z)^2 = (1/u^2)/(u^(-a))^(2*j) := by
    have he : (u^(-a))^j = (u^(a*(j:ℝ)))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, neg_mul, Real.rpow_neg hu.le]
    rw [Nat.mul_comm 2 j, pow_mul, he, ← hratio u hu]
    dsimp [pairedLayerRadius]
    rw [inv_pow, div_inv_eq_mul]; ring
  have hceil : (roundedLayerLength a v j:ℝ) < (pairedLayerRadius a v j)^2/v^2+1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [hratio v hv0] at hceil
  rw [mul_div_assoc, ← hr]
  linarith only [hceil,h3,h4]

theorem rounded_pair_length (a u v : ℝ) (hu : 0 < u) (huv : u ≤ v)
    (hv : v ≤ 1) (ha : 0 < a) (j : Fin ⌈1/a⌉₊) :
    ((roundedLayerLength a u j.val + roundedLayerLength a v j.val : ℕ):ℝ) ≤
      4*(1/u^2)/(u^(-a))^(2*j.val) := by
  have hj : (j.val:ℝ) < 1/a := Nat.lt_ceil.mp j.isLt
  have h : a*(j.val:ℝ) ≤ 1 := by
    rw [mul_comm]; exact ((lt_div_iff₀ ha).mp hj).le
  have h1 := rounded_length_at_finer_mesh a u u j.val hu le_rfl (huv.trans hv) h
  have h2 := rounded_length_at_finer_mesh a u v j.val hu huv hv h
  rw [Nat.cast_add]
  rw [mul_div_assoc] at h1 h2 ⊢
  linarith only [h1,h2]

noncomputable def pairedPrefixCap {n : ℕ} (g : Fin n → ℝ) (j : Fin n) : ℕ :=
  ∑ k : Fin n, if k.val ≤ j.val then ⌈g k⌉₊ else 0

theorem paired_prefix_cap_mono {n : ℕ} (g : Fin n → ℝ)
    (i j : Fin n) (h : i.val ≤ j.val) : pairedPrefixCap g i ≤ pairedPrefixCap g j := by
  unfold pairedPrefixCap
  apply sum_le_sum
  intro k _
  by_cases hk : k.val ≤ i.val
  · rw [if_pos hk, if_pos (hk.trans h)]
  · rw [if_neg hk]; exact Nat.zero_le _

#print axioms rounded_length_at_finer_mesh
#print axioms rounded_pair_length
#print axioms paired_prefix_cap_mono


/-- Both resolutions use the same upper degree envelope. The rounded
lengths, alphabet and degree monotonicity are derived here. -/
theorem rounded_mesh_column_discrepancy {I : Type*} [Fintype I] [DecidableEq I]
    (l v : ℕ) (a : ℝ) (ha : 0 < a) (S : Finset ((I → ℝ) × (Fin ⌈1/a⌉₊ → ℕ)))
    (G : I → Finset ((I → ℝ) × (Fin ⌈1/a⌉₊ → ℕ)))
    (chi z x y : I → ℝ) (f : ℝ → ℝ)
    (u₂ b e w : ℝ)
    (c tau t c0 d W V r V0 T p lip J : ℝ)
    (hc : 0 < c) (htau : 0 < tau) (ht : 0 < t)
    (hu1 : c*tau*t ≤ 1) (hmesh : (c*tau*t)*(2:ℝ)^l*(2:ℝ)^v ≤ 1)
    (hc0 : 0 < c0) (hd : 0 < d)
    (hW : 1 ≤ W) (hp : 1 ≤ p) (hV : 1 ≤ V)
    (hr : 0 ≤ r) (hV0 : 1 ≤ V0) (hT : 1 ≤ T)
    (huv : c*tau*t ≤ u₂) (hv : u₂ ≤ 1)
    (hVmax : V ≤ V0/(c*tau*t)) (hrmax : r ≤ T/(c*tau*t))
    (hb : 0 ≤ b) (he : 0 ≤ e) (hb' : b ≤ W*r^p) (he' : e ≤ W*r^p)
    (hw : 0 < w) (hw' : 1/w ≤ V^2)
    :
    let n := ⌈1/a⌉₊
    let hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
    let u₁ := c*tau*t
    let N₁ := fun j : Fin n => roundedLayerLength a u₁ j.val
    let N₂ := fun j : Fin n => roundedLayerLength a u₂ j.val
    let g := fun k : Fin n => 1+(pairedConcreteStageBase a u₁
        (c0/(d*((l:ℝ)+1)^2*((v:ℝ)+1)^2)) W p k.val)^
        (8*((16*(⌈2*u₁^(-a)⌉₊:ℝ))^k.val*p)*(⌈2*u₁^(-a)⌉₊:ℝ))
    let D := pairedPrefixCap g
    (∀ j, (∑ k ∈ S, k.2 j) ≤ N₁ j + N₂ j) →
    (∀ k ∈ S, ∃ i, k.1 i ≠ 0) →
    (∀ k ∈ S, k.2 ≠ 0) →
    (∀ k ∈ S, ∀ i, k.1 i ≠ 0 → k ∈ G i) →
    (∀ i, ∀ k ∈ G i, k.2 ≠ 0 →
      |∑ j, chi j*k.1 j| ≤ Real.sqrt (32*∑ j, (k.2 j:ℝ)*pairedColumnCharge hn N₁ N₂ D D u₁ u₂ b e w j) *
        Real.sqrt (∑ j, (k.1 j)^2)) →
    (∀ k ∈ S, ∀ m ∈ S, ∀ i, k.1 i ≠ 0 → m.1 i ≠ 0 → k = m) →
    (∀ i, (∑ k ∈ S, k.1 i) = f (x i)-f (y i)) →
    (∀ q, f q ≠ 0 → t/2 ≤ |q| ∧ |q| ≤ 2*t) →
    (0 ≤ lip) →
    (0 ≤ J) →
    (2*tau*t ≤ t/4) →
    (∀ i, |x i-z i| ≤ tau*t) →
    (∀ i, |y i-z i| ≤ 2*tau*t) →
    (∀ q e, |f q-f e| ≤ lip*|q-e|) →
    (lip ≤ J*t^(p-1)) →
    let C := pairedDictionaryConstant n a 4 (max 1 (d/c0)) V0 T p
    let H := 1+Real.log (2+W)
    let K := 2*(n:ℝ)*4*C*(2+Real.log 2+1/a)*(c^(-1-a))^2
    let B := 9*J^2*(4:ℝ)^p
    let F := ∑ i ∈ univ.filter (fun i => t/4 ≤ |z i| ∧ |z i| ≤ 3*t), |z i|^p
    |∑ i, chi i*(f (x i)-f (y i))| ≤
      Real.sqrt (12*(2:ℝ)^n) * (Real.sqrt (32*K*B*H)*tau^(-a)*t^(p/2-1-a)*Real.sqrt F) := by
  intro n hn u₁ N₁ N₂ g D hprofile hne hnz hroot hcolor hdis hg hf hlip hJ hsmall hx hy hLip hlipJ
  have hu : 0 < u₁ := by dsimp [u₁]; positivity
  let Q := 1+2/u₁^4
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hq : 1+2/u₂^4 ≤ 2+Q := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
      (pow_pos hu 4) (pow_le_pow_left₀ hu.le huv 4)
    dsimp [Q]; linarith only [h]
  exact two_column_grid_band_discrepancy n l v S G chi z x y f N₁ N₂ D D hn u₁ u₂ b e w
    a c tau t 4 c0 d Q W V r V0 T p lip J ha hc htau ht hu1 hmesh hc0 hd (by norm_num)
    hW hp hQ hV hr hV0 hT (rounded_pair_length a u₁ u₂ hu huv hv ha)
    (show Q ≤ 2*Q by linarith only [hQ]) hVmax hrmax
    (fun j => show D j + D j ≤ 2*D j by rw [two_mul]) hprofile hu (hu.trans_le huv)
    (paired_prefix_cap_mono g) (paired_prefix_cap_mono g) hb he hb' he'
    (show Q ≤ 2+Q by linarith) hq hw hw' hne hnz hroot hcolor hdis hg hf hlip hJ hsmall
    hx hy hLip hlipJ

#print axioms rounded_mesh_column_discrepancy


/-- At positive exponents the radius term is absorbed by the constant
branch of the maximum. At negative exponents it decreases with the mesh. -/
theorem paired_radius_max_antitone (a u v : ℝ) (j : ℕ)
    (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    max 2 ((pairedLayerRadius a v j)^2/(4*v)) ≤
      max 2 ((pairedLayerRadius a u j)^2/(4*u)) := by
  let z := a*(j:ℝ)*2-1
  have hv0 := hu.trans_le huv
  have he (x : ℝ) (hx : 0 < x) :
      (pairedLayerRadius a x j)^2/(4*x) = x^z/4 := by
    dsimp [pairedLayerRadius,z]
    rw [Real.rpow_sub hx, Real.rpow_one, Real.rpow_mul hx.le (a*(j:ℝ)) 2,
      show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast]
    ring
  rw [he v hv0, he u hu]
  apply max_le (le_max_left _ _)
  rcases le_total z 0 with hz | hz
  · exact (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hu huv hz) (by norm_num : (0:ℝ) ≤ 4)).trans
      (le_max_right _ _)
  · have h := Real.rpow_le_one hv0.le hv hz
    exact (show v^z/4 ≤ 2 by linarith only [h]).trans (le_max_left _ _)

theorem paired_budget_mesh_order (a u v w y R S : ℝ) (i k j : ℕ)
    (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1)
    (hw : 0 < w) (hwy : w ≤ y) (hy : y ≤ 1)
    (hi : 1 ≤ i) (hik : i ≤ k) (hS : 1 ≤ S) (hsr : S ≤ R) :
    1 ≤ pairedStageBudget i y v (pairedLayerRadius a v j) S ∧
    pairedStageBudget i y v (pairedLayerRadius a v j) S ≤
      pairedStageBudget k w u (pairedLayerRadius a u j) R := by
  have hy0 := hw.trans_le hwy
  have hi' : (1:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi
  have hpow : 1 ≤ y^(-2:ℝ) := (Real.rpow_zero y).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge hy0 hy (by norm_num))
  have h1 : 1 ≤ 40*(i:ℝ)*y^(-2:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hi']) hpow
  have h2 : 1 ≤ (2:ℝ)^(2*i-1)*max 2 ((pairedLayerRadius a v j)^2/(4*v)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      ((show (1:ℝ) ≤ 2 by norm_num).trans (le_max_left _ _))
  have h3 : 40*(i:ℝ)*y^(-2:ℝ) ≤ 40*(k:ℝ)*w^(-2:ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hik) (by norm_num))
      (Real.rpow_le_rpow_of_nonpos hw hwy (by norm_num)) (zero_le_one.trans hpow)
      (by positivity)
  have h4 := mul_le_mul
    (show (2:ℝ)^(2*i-1) ≤ (2:ℝ)^(2*k-1) from pow_le_pow_right₀ (by norm_num) (by omega))
    (paired_radius_max_antitone a u v j hu huv hv) (by positivity) (by positivity)
  exact ⟨one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) hS,
    mul_le_mul (mul_le_mul h3 h4 (zero_le_one.trans h2) (by positivity)) hsr
      (zero_le_one.trans hS) (by positivity)⟩

theorem paired_stage_mesh_order (a u v w y W p : ℝ)
    (ha : 0 < a) (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1)
    (hw : 0 < w) (hwy : w ≤ y) (hy : y ≤ 1)
    (hW : 1 ≤ W) (hp : 0 < p) (j : ℕ) :
    1 ≤ pairedConcreteStageBase a v y W p j ∧
    pairedConcreteStageBase a v y W p j ≤ pairedConcreteStageBase a u w W p j := by
  let i := ⌈2*v^(-a)⌉₊
  let k := ⌈2*u^(-a)⌉₊
  let R := W^(1/p)
  let X := pairedLayerMoment i a v y R
  let Y := pairedLayerMoment k a u w R
  have hv0 := hu.trans_le huv
  have hi : 1 ≤ i := Nat.ceil_pos.mpr (by positivity)
  have hik : i ≤ k := Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hu huv (neg_nonpos.mpr ha.le)) (by norm_num))
  have hm (t : ℕ) : 1 ≤ X t ∧ X t ≤ Y t := by
    induction t with
    | zero =>
      change 1 ≤ R ∧ R ≤ R
      exact ⟨(Real.one_rpow (1/p)).symm.le.trans
        (Real.rpow_le_rpow zero_le_one hW (by positivity)), le_rfl⟩
    | succ t ih =>
      obtain ⟨h1,h2⟩ := paired_budget_mesh_order a u v w y (Y t) (X t) i k t
        hu huv hv hw hwy hy hi hik ih.1 ih.2
      change 1 ≤ 4*pairedStageBudget i y v (pairedLayerRadius a v t) (X t)/v ∧
        4*pairedStageBudget i y v (pairedLayerRadius a v t) (X t)/v ≤
        4*pairedStageBudget k w u (pairedLayerRadius a u t) (Y t)/u
      refine ⟨(le_div_iff₀ hv0).2 (by linarith only [hv,h1]),?_⟩
      exact (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (zero_le_one.trans h1))
        hu huv).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (by norm_num)) hu.le)
  obtain ⟨h1,h2⟩ := paired_budget_mesh_order a u v w y (Y j) (X j) i k j
    hu huv hv hw hwy hy hi hik (hm j).1 (hm j).2
  have hv2 : v^2 ≤ 1 := by nlinarith only [hv,hv0]
  refine ⟨(le_div_iff₀ (pow_pos hv0 2)).2 ?_,?_⟩
  · rw [one_mul]; exact hv2.trans h1
  · exact (div_le_div_of_nonneg_left (zero_le_one.trans h1) (pow_pos hu 2)
      (pow_le_pow_left₀ hu.le huv 2)).trans (div_le_div_of_nonneg_right h2 (sq_nonneg u))


noncomputable def pairedMeshDegree (a u w W p : ℝ) (j : ℕ) : ℝ :=
  let k := ⌈2*u^(-a)⌉₊
  1+(pairedConcreteStageBase a u w W p j)^(8*((16*(k:ℝ))^j*p)*(k:ℝ))

theorem paired_mesh_degree_order (a u v w y W p : ℝ)
    (ha : 0 < a) (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1)
    (hw : 0 < w) (hwy : w ≤ y) (hy : y ≤ 1)
    (hW : 1 ≤ W) (hp : 0 < p) (j : ℕ) :
    pairedMeshDegree a v y W p j ≤ pairedMeshDegree a u w W p j := by
  let i := ⌈2*v^(-a)⌉₊
  let k := ⌈2*u^(-a)⌉₊
  have hik : i ≤ k := Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hu huv (neg_nonpos.mpr ha.le)) (by norm_num))
  have hc : (i:ℝ) ≤ (k:ℝ) := Nat.cast_le.mpr hik
  have he : 8*((16*(i:ℝ))^j*p)*(i:ℝ) ≤ 8*((16*(k:ℝ))^j*p)*(k:ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hc (by norm_num)) j)
      hp.le) (by norm_num)) hc (by positivity) (by positivity)
  obtain ⟨h1,h2⟩ := paired_stage_mesh_order a u v w y W p ha hu huv hv hw hwy hy hW hp j
  exact add_le_add_left ((Real.rpow_le_rpow_of_exponent_le h1 he).trans
    (Real.rpow_le_rpow (zero_le_one.trans h1) h2 (by positivity))) 1

theorem paired_mesh_prefix_order {n : ℕ} (a u v w y W p : ℝ)
    (ha : 0 < a) (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1)
    (hw : 0 < w) (hwy : w ≤ y) (hy : y ≤ 1)
    (hW : 1 ≤ W) (hp : 0 < p) (j : Fin n) :
    pairedPrefixCap (fun t => pairedMeshDegree a v y W p t.val) j ≤
    pairedPrefixCap (fun t => pairedMeshDegree a u w W p t.val) j := by
  unfold pairedPrefixCap
  apply sum_le_sum
  intro t _
  by_cases h : t.val ≤ j.val
  · rw [if_pos h,if_pos h]
    exact Nat.ceil_mono (paired_mesh_degree_order a u v w y W p ha hu huv hv hw hwy hy hW hp _)
  · rw [if_neg h,if_neg h]

#print axioms paired_radius_max_antitone
#print axioms paired_budget_mesh_order
#print axioms paired_stage_mesh_order
#print axioms paired_mesh_degree_order
#print axioms paired_mesh_prefix_order


/-- Consecutive levels use their own degree sequences and discard fractions. -/
theorem consecutive_mesh_column_discrepancy {I : Type*} [Fintype I] [DecidableEq I]
    (l v : ℕ) (hv1 : 1 ≤ v) (a : ℝ) (ha : 0 < a) (S : Finset ((I → ℝ) × (Fin ⌈1/a⌉₊ → ℕ)))
    (G : I → Finset ((I → ℝ) × (Fin ⌈1/a⌉₊ → ℕ)))
    (chi z x y : I → ℝ) (f : ℝ → ℝ)
    (u₂ b e w : ℝ)
    (c tau t c0 d W V r V0 T p lip J : ℝ)
    (hc : 0 < c) (htau : 0 < tau) (ht : 0 < t)
    (hu1 : c*tau*t ≤ 1) (hmesh : (c*tau*t)*(2:ℝ)^l*(2:ℝ)^v ≤ 1)
    (hc0 : 0 < c0) (hd : 0 < d) (hcd : c0 ≤ d)
    (hW : 1 ≤ W) (hp : 1 ≤ p) (hV : 1 ≤ V)
    (hr : 0 ≤ r) (hV0 : 1 ≤ V0) (hT : 1 ≤ T)
    (huv : c*tau*t ≤ u₂) (hv : u₂ ≤ 1)
    (hVmax : V ≤ V0/(c*tau*t)) (hrmax : r ≤ T/(c*tau*t))
    (hb : 0 ≤ b) (he : 0 ≤ e) (hb' : b ≤ W*r^p) (he' : e ≤ W*r^p)
    (hw : 0 < w) (hw' : 1/w ≤ V^2)
    :
    let n := ⌈1/a⌉₊
    let hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
    let u₁ := c*tau*t
    let N₁ := fun j : Fin n => roundedLayerLength a u₁ j.val
    let N₂ := fun j : Fin n => roundedLayerLength a u₂ j.val
    let g := fun k : Fin n => 1+(pairedConcreteStageBase a u₁
        (c0/(d*((l:ℝ)+1)^2*((v:ℝ)+1)^2)) W p k.val)^
        (8*((16*(⌈2*u₁^(-a)⌉₊:ℝ))^k.val*p)*(⌈2*u₁^(-a)⌉₊:ℝ))
    let D := pairedPrefixCap g
    let g₂ := fun k : Fin n => pairedMeshDegree a u₂ (c0/(d*((l:ℝ)+1)^2*(v:ℝ)^2)) W p k.val
    let D₂ := pairedPrefixCap g₂
    (∀ j, (∑ k ∈ S, k.2 j) ≤ N₁ j + N₂ j) →
    (∀ k ∈ S, ∃ i, k.1 i ≠ 0) →
    (∀ k ∈ S, k.2 ≠ 0) →
    (∀ k ∈ S, ∀ i, k.1 i ≠ 0 → k ∈ G i) →
    (∀ i, ∀ k ∈ G i, k.2 ≠ 0 →
      |∑ j, chi j*k.1 j| ≤ Real.sqrt (32*∑ j, (k.2 j:ℝ)*pairedColumnCharge hn N₁ N₂ D D₂ u₁ u₂ b e w j) *
        Real.sqrt (∑ j, (k.1 j)^2)) →
    (∀ k ∈ S, ∀ m ∈ S, ∀ i, k.1 i ≠ 0 → m.1 i ≠ 0 → k = m) →
    (∀ i, (∑ k ∈ S, k.1 i) = f (x i)-f (y i)) →
    (∀ q, f q ≠ 0 → t/2 ≤ |q| ∧ |q| ≤ 2*t) →
    (0 ≤ lip) →
    (0 ≤ J) →
    (2*tau*t ≤ t/4) →
    (∀ i, |x i-z i| ≤ tau*t) →
    (∀ i, |y i-z i| ≤ 2*tau*t) →
    (∀ q e, |f q-f e| ≤ lip*|q-e|) →
    (lip ≤ J*t^(p-1)) →
    let C := pairedDictionaryConstant n a 4 (max 1 (d/c0)) V0 T p
    let H := 1+Real.log (2+W)
    let K := 2*(n:ℝ)*4*C*(2+Real.log 2+1/a)*(c^(-1-a))^2
    let B := 9*J^2*(4:ℝ)^p
    let F := ∑ i ∈ univ.filter (fun i => t/4 ≤ |z i| ∧ |z i| ≤ 3*t), |z i|^p
    |∑ i, chi i*(f (x i)-f (y i))| ≤
      Real.sqrt (12*(2:ℝ)^n) * (Real.sqrt (32*K*B*H)*tau^(-a)*t^(p/2-1-a)*Real.sqrt F) := by
  intro n hn u₁ N₁ N₂ g D g₂ D₂ hprofile hne hnz hroot hcolor hdis hg hf hlip hJ hsmall hx hy hLip hlipJ
  have hu : 0 < u₁ := by dsimp [u₁]; positivity
  let Q := 1+2/u₁^4
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hq : 1+2/u₂^4 ≤ 2+Q := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
      (pow_pos hu 4) (pow_le_pow_left₀ hu.le huv 4)
    dsimp [Q]; linarith only [h]
  have hv' : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv1
  have hv0 := zero_lt_one.trans_le hv'
  let q := d*((l:ℝ)+1)^2
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : d ≤ q := by
    have hl : 1 ≤ (l:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ ((l:ℝ)+1)^2 from one_le_pow₀ hl) hd.le
  have hyDiscard : c0/(q*(v:ℝ)^2) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < q*(v:ℝ)^2)).2
    rw [one_mul]
    have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ (v:ℝ)^2 from one_le_pow₀ hv') hq0.le
    rw [mul_one] at hmul
    exact (hcd.trans hq1).trans hmul
  have hwy : c0/(q*((v:ℝ)+1)^2) ≤ c0/(q*(v:ℝ)^2) :=
    div_le_div_of_nonneg_left hc0.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0.le (by linarith) 2) hq0.le)
  have hdeg (j : Fin n) : D₂ j ≤ D j :=
    paired_mesh_prefix_order a u₁ u₂ (c0/(q*((v:ℝ)+1)^2)) (c0/(q*(v:ℝ)^2)) W p
      ha hu huv hv (by positivity) hwy hyDiscard hW (zero_lt_one.trans_le hp) j
  exact two_column_grid_band_discrepancy n l v S G chi z x y f N₁ N₂ D D₂ hn u₁ u₂ b e w
    a c tau t 4 c0 d Q W V r V0 T p lip J ha hc htau ht hu1 hmesh hc0 hd (by norm_num)
    hW hp hQ hV hr hV0 hT (rounded_pair_length a u₁ u₂ hu huv hv ha)
    (show Q ≤ 2*Q by linarith only [hQ]) hVmax hrmax
    (fun j => show D j + D₂ j ≤ 2*D j by rw [two_mul]; exact Nat.add_le_add_left (hdeg j) _) hprofile hu (hu.trans_le huv)
    (paired_prefix_cap_mono g) (paired_prefix_cap_mono g₂) hb he hb' he'
    (show Q ≤ 2+Q by linarith) hq hw hw' hne hnz hroot hcolor hdis hg hf hlip hJ hsmall
    hx hy hLip hlipJ

#print axioms consecutive_mesh_column_discrepancy


namespace BandSum
theorem paired_sum_budget {V T : Type*}
    (S : Finset V) (H : Finset T) (D : V → T → ℝ)
    (A : V → ℝ) (B R : T → ℝ) (L U Q F : ℝ)
    (hL : 0 ≤ L)
    (hA : ∀ v ∈ S, 0 ≤ A v)
    (hB : ∀ t ∈ H, 0 ≤ B t)
    (hD : ∀ v ∈ S, ∀ t ∈ H, |D v t| ≤ L*A v*B t)
    (hU : (∑ v ∈ S, A v) ≤ U)
    (hQ : (∑ t ∈ H, B t) ≤ Q)
    (hF : (∑ t ∈ H, |R t|) ≤ F) :
    |(∑ v ∈ S, ∑ t ∈ H, D v t)+(∑ t ∈ H, R t)| ≤ L*U*Q+F := by
  have hU0 : 0 ≤ U := (Finset.sum_nonneg hA).trans hU
  have hDsum : |∑ v ∈ S, ∑ t ∈ H, D v t| ≤ L*U*Q := by
    calc
      _ ≤ ∑ v ∈ S, |∑ t ∈ H, D v t| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sum_le S (fun v => ∑ t ∈ H, D v t))
      _ ≤ ∑ v ∈ S, ∑ t ∈ H, L*A v*B t := by
        apply Finset.sum_le_sum
        intro v hv
        calc
          _ ≤ ∑ t ∈ H, |D v t| := by
            simpa only [Real.norm_eq_abs] using (norm_sum_le H (D v))
          _ ≤ _ := Finset.sum_le_sum (fun t ht => hD v hv t ht)
      _ = ∑ v ∈ S, (L*A v)*(∑ t ∈ H, B t) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
      _ = L*(∑ v ∈ S, A v)*(∑ t ∈ H, B t) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ L*U*Q := by
        have hAB : 0 ≤ ∑ t ∈ H, B t := Finset.sum_nonneg hB
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hU hL) hAB).trans
          (mul_le_mul_of_nonneg_left hQ (mul_nonneg hL hU0))
  have hRsum : |∑ t ∈ H, R t| ≤ F := by
    have htriangle : |∑ t ∈ H, R t| ≤ ∑ t ∈ H, |R t| := by
      simpa only [Real.norm_eq_abs] using (norm_sum_le H R)
    exact htriangle.trans hF
  exact (abs_add_le _ _).trans (add_le_add hDsum hRsum)

#print axioms paired_sum_budget

/-- Finite geometric identity, valid for growing and decaying ratios. -/
theorem geometric_sum_mul_one_sub (r : ℝ) (m : ℕ) :
    (∑ k ∈ range m, r^k)*(1-r) = 1-r^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,add_mul,ih,pow_succ]
    ring

theorem geometric_decay_sum (r : ℝ) (m : ℕ) (hr : 0 ≤ r) (hr1 : r < 1) :
    (∑ k ∈ range m, r^k) ≤ 1/(1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr1)).2
  rw [geometric_sum_mul_one_sub]
  exact sub_le_self _ (pow_nonneg hr m)

/-- The cost in resolution is dominated by the finest resolution.
The actual ratio is X=2^a. -/
theorem resolution_geometric_sum (X : ℝ) (v : ℕ) (hX : 1 < X) :
    (∑ k ∈ range (v+1), X^k) ≤ X^(v+1)/(X-1) := by
  apply (le_div_iff₀ (sub_pos.mpr hX)).2
  have h := geometric_sum_mul_one_sub X (v+1)
  calc
    (∑ k ∈ range (v+1), X^k)*(X-1) = -((∑ k ∈ range (v+1), X^k)*(1-X)) := by ring
    _ = X^(v+1)-1 := by rw [h]; ring
    _ ≤ X^(v+1) := sub_le_self _ zero_le_one

/-- Cauchy--Schwarz and the geometric height factor. The ratio r
is 2^{-kappa}, where kappa=p/2-1-a is positive. -/
theorem height_geometric_sqrt_sum (r F : ℝ) (m : ℕ) (E : ℕ → ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hE : ∀ k, 0 ≤ E k)
    (hF : (∑ k ∈ range m, E k) ≤ F) :
    (∑ k ∈ range m, r^k*Real.sqrt (E k)) ≤
      Real.sqrt ((1/(1-r^2))*F) := by
  have hrr : r^2 < 1 := by
    have h := mul_nonneg hr (sub_nonneg.mpr hr1.le)
    nlinarith only [hr1,h]
  have hp : ∀ k : ℕ, (r^k)^2 = (r^2)^k := by
    intro k
    calc
      (r^k)^2 = r^(k*2) := (pow_mul r k 2).symm
      _ = r^(2*k) := by rw [Nat.mul_comm k 2]
      _ = (r^2)^k := pow_mul r 2 k
  have hb : (∑ k ∈ range m, (r^k)^2) ≤ 1/(1-r^2) := by
    simp_rw [hp]
    exact geometric_decay_sum (r^2) m (sq_nonneg r) hrr
  have he : (∑ k ∈ range m, (Real.sqrt (E k))^2) ≤ F := by
    have hs (k : ℕ) : (Real.sqrt (E k))^2 = E k := Real.sq_sqrt (hE k)
    simp_rw [hs]
    exact hF
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := range m)
    (f := fun k => r^k) (g := fun k => Real.sqrt (E k))
  have hbound : (∑ k ∈ range m, r^k*Real.sqrt (E k))^2 ≤
      (1/(1-r^2))*F :=
    hcs.trans ((mul_le_mul_of_nonneg_right hb
      (sum_nonneg (fun k _ => sq_nonneg (Real.sqrt (E k))))).trans
      (mul_le_mul_of_nonneg_left he (one_div_nonneg.mpr (sub_nonneg.mpr hrr.le))))
  have hpos : 0 ≤ ∑ k ∈ range m, r^k*Real.sqrt (E k) :=
    sum_nonneg (fun k _ => mul_nonneg (pow_nonneg hr _) (Real.sqrt_nonneg _))
  have h := Real.sqrt_le_sqrt hbound
  rwa [Real.sqrt_sq hpos] at h

/-- Sum the paired discrepancy estimates over the full finite grid and
add the terminal error. No factor depending on the number of heights
is introduced. X=2^a and r=2^{-kappa}. -/
theorem rooted_grid_discrepancy_sum (X r F L eps : ℝ)
    (v m : ℕ) (E R : ℕ → ℝ) (D : ℕ → ℕ → ℝ)
    (hX : 1 < X) (hr : 0 ≤ r) (hr1 : r < 1)
    (hE : ∀ k, 0 ≤ E k) (hF : (∑ k ∈ range m, E k) ≤ F)
    (hL : 0 ≤ L) (heps : 0 ≤ eps)
    (hD : ∀ i ∈ range (v+1), ∀ j ∈ range m,
      |D i j| ≤ L*X^i*(r^j*Real.sqrt (E j)))
    (hR : ∀ j ∈ range m, |R j| ≤ eps*E j) :
    |(∑ i ∈ range (v+1), ∑ j ∈ range m, D i j)+(∑ j ∈ range m, R j)| ≤
      L*(X^(v+1)/(X-1))*Real.sqrt ((1/(1-r^2))*F)+eps*F := by
  have hterm : (∑ j ∈ range m, |R j|) ≤ eps*F := by
    calc
      _ ≤ ∑ j ∈ range m, eps*E j := sum_le_sum hR
      _ = eps*(∑ j ∈ range m, E j) := by rw [mul_sum]
      _ ≤ eps*F := mul_le_mul_of_nonneg_left hF heps
  exact paired_sum_budget (range (v+1)) (range m) D
    (fun i => X^i) (fun j => r^j*Real.sqrt (E j)) R L
    (X^(v+1)/(X-1)) (Real.sqrt ((1/(1-r^2))*F)) (eps*F)
    hL (fun i _ => pow_nonneg (by linarith only [hX]) i)
    (fun j _ => mul_nonneg (pow_nonneg hr j) (Real.sqrt_nonneg _))
    hD (resolution_geometric_sum X v hX)
    (height_geometric_sqrt_sum r F m E hr hr1 hE hF) hterm

#print axioms geometric_sum_mul_one_sub
#print axioms geometric_decay_sum
#print axioms resolution_geometric_sum
#print axioms height_geometric_sqrt_sum
#print axioms rooted_grid_discrepancy_sum

noncomputable def scalarDyadicHeight (i : ℕ) : ℝ := 1/2^i
noncomputable def scalarDyadicResolution (i : ℕ) : ℝ := 1/(256*2^i)

/-- Two enlarged dyadic height bands separated by four levels
cannot contain the same coordinate. The factor 4 here comes from
the exact enlarged band [t/4,3t], not the size of the grid. -/
theorem dyadic_height_gap_scalar (i j : ℕ) (hij : i+4 ≤ j) :
    16*scalarDyadicHeight j ≤ scalarDyadicHeight i := by
  have hp : (2:ℝ)^(i+4) ≤ 2^j :=
    pow_le_pow_right₀ (by norm_num) hij
  rw [pow_add] at hp
  norm_num at hp
  unfold scalarDyadicHeight
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity : (0:ℝ) < 2^j)
    (by positivity : (0:ℝ) < 2^i)).2
  simpa only [mul_comm (16:ℝ),one_mul] using hp

/-- At most four enlarged height bands can meet at any real number. -/
theorem dyadic_height_overlap_scalar (m : ℕ) (x : ℝ) :
    ((range m).filter (fun j => scalarDyadicHeight j/4 ≤ |x| ∧
      |x| ≤ 3*scalarDyadicHeight j)).card ≤ 4 := by
  classical
  let S := (range m).filter (fun j => scalarDyadicHeight j/4 ≤ |x| ∧
      |x| ≤ 3*scalarDyadicHeight j)
  change S.card ≤ 4
  by_cases hs : S.Nonempty
  · let k := S.min' hs
    have hk : k ∈ S := min'_mem S hs
    have hx := (mem_filter.mp hk).2.1
    have hsub : S ⊆ Ico k (k+4) := by
      intro j hj
      have hkj : k ≤ j := min'_le S j hj
      have hy := (mem_filter.mp hj).2.2
      refine mem_Ico.mpr ⟨hkj,?_⟩
      by_contra h
      have hgap := dyadic_height_gap_scalar k j (Nat.le_of_not_gt h)
      have hpos : 0 < scalarDyadicHeight j := by unfold scalarDyadicHeight; positivity
      linarith only [hx,hy,hgap,hpos]
    exact (card_le_card hsub).trans (by simp [Nat.card_Ico])
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hs
    simp [he]

/-- The energy charged to enlarged height bands is bounded by four
times the original moment, independently of the number of heights. -/
theorem dyadic_height_moment_budget_scalar {I : Type*} [Fintype I]
    (m : ℕ) (z : I → ℝ) (p : ℝ) :
    (∑ j ∈ range m, ∑ i ∈ univ.filter
      (fun i => scalarDyadicHeight j/4 ≤ |z i| ∧ |z i| ≤ 3*scalarDyadicHeight j),
      |z i|^p) ≤ 4*∑ i, |z i|^p := by
  classical
  let S := fun i : I => (range m).filter (fun j =>
      scalarDyadicHeight j/4 ≤ |z i| ∧ |z i| ≤ 3*scalarDyadicHeight j)
  calc
    _ = ∑ i : I, ∑ j ∈ S i, |z i|^p := by
      simp only [S,sum_filter]
      exact sum_comm
    _ = ∑ i : I, ((S i).card:ℝ)*|z i|^p := by
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i : I, 4*|z i|^p := by
      apply sum_le_sum
      intro i _
      have hc : ((S i).card:ℝ) ≤ 4 := by
        exact_mod_cast dyadic_height_overlap_scalar m (z i)
      exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (abs_nonneg _) _)
    _ = _ := by rw [mul_sum]

#print axioms dyadic_height_gap_scalar
#print axioms dyadic_height_overlap_scalar
#print axioms dyadic_height_moment_budget_scalar



/-- The exact real power of a dyadic height, in geometric form. -/
theorem dyadic_height_rpow_scalar (j : ℕ) (k : ℝ) :
    (scalarDyadicHeight j)^k = ((2:ℝ)^(-k))^j := by
  have h : ((2:ℝ)^j)^k = ((2:ℝ)^k)^j := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm (j:ℝ) k, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  unfold scalarDyadicHeight
  rw [Real.div_rpow zero_le_one (by positivity) k, Real.one_rpow,
    h, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_pow, one_div]

/-- The initial mesh factor 256 is retained exactly. -/
theorem dyadic_resolution_negative_rpow_scalar (i : ℕ) (a : ℝ) :
    (scalarDyadicResolution i)^(-a) = (256:ℝ)^a*((2:ℝ)^a)^i := by
  have h : scalarDyadicResolution i = (1/256)*scalarDyadicHeight i := by
    unfold scalarDyadicResolution scalarDyadicHeight
    field_simp [pow_ne_zero i (by norm_num : (2:ℝ) ≠ 0)]
  rw [h, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/256)
    (by unfold scalarDyadicHeight; positivity), dyadic_height_rpow_scalar, neg_neg]
  have h256 : ((1/256:ℝ))^(-a) = (256:ℝ)^a := by
    rw [Real.div_rpow zero_le_one (by norm_num) (-a),
      Real.one_rpow, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 256),
      one_div, inv_inv]
  rw [h256]

/-- Sum a bound in the actual height and resolution variables.
The energy budget is derived from the overlap lemma, and the
geometric ratios are calculated from real powers, not assumed. -/
theorem rooted_dyadic_moment_discrepancy_sum_scalar {I : Type*} [Fintype I]
    (z : I → ℝ) (p a k L eps : ℝ) (v m : ℕ)
    (R : ℕ → ℝ) (D : ℕ → ℕ → ℝ)
    (ha : 0 < a) (hk : 0 < k) (hL : 0 ≤ L) (heps : 0 ≤ eps) :
    let E := fun j => ∑ i ∈ univ.filter
      (fun i => scalarDyadicHeight j/4 ≤ |z i| ∧ |z i| ≤ 3*scalarDyadicHeight j),
      |z i|^p
    let F := ∑ i, |z i|^p
    (∀ i ∈ range (v+1), ∀ j ∈ range m,
      |D i j| ≤ L*(scalarDyadicResolution i)^(-a)*
        ((scalarDyadicHeight j)^k*Real.sqrt (E j))) →
    (∀ j ∈ range m, |R j| ≤ eps*E j) →
    |(∑ i ∈ range (v+1), ∑ j ∈ range m, D i j)+(∑ j ∈ range m, R j)| ≤
      (L*(256:ℝ)^a)*(((2:ℝ)^a)^(v+1)/((2:ℝ)^a-1))*
        Real.sqrt ((1/(1-((2:ℝ)^(-k))^2))*(4*F))+eps*(4*F) := by
  classical
  intro E F hD hR
  have hE (j : ℕ) : 0 ≤ E j :=
    sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg (z i)) p)
  have hF : (∑ j ∈ range m, E j) ≤ 4*F :=
    dyadic_height_moment_budget_scalar m z p
  have hX : 1 < (2:ℝ)^a := Real.one_lt_rpow (by norm_num) ha
  have hr : 0 ≤ (2:ℝ)^(-k) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2:ℝ)^(-k) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hk)
  refine rooted_grid_discrepancy_sum ((2:ℝ)^a) ((2:ℝ)^(-k))
    (4*F) (L*(256:ℝ)^a) eps v m E R D hX hr hr1 hE hF
    (mul_nonneg hL (Real.rpow_nonneg (by norm_num) _)) heps ?_ hR
  intro i hi j hj
  have h := hD i hi j hj
  rw [dyadic_resolution_negative_rpow_scalar, dyadic_height_rpow_scalar] at h
  exact h.trans_eq (by ring)

#print axioms dyadic_height_rpow_scalar
#print axioms dyadic_resolution_negative_rpow_scalar
#print axioms rooted_dyadic_moment_discrepancy_sum_scalar


/-- One coloring is used throughout. The differences telescope before
the terminal errors are added. -/
theorem colored_band_sum {I : Type*} [Fintype I]
    (chi z : I → ℝ) (f : ℕ → ℝ → ℝ) (x : ℕ → ℕ → I → ℝ)
    (p a L eps : ℝ) (v m : ℕ)
    (ha : 0 < a) (hk : 0 < p/2-1-a) (hL : 0 ≤ L) (heps : 0 ≤ eps) :
    let E := fun j => ∑ i ∈ univ.filter
      (fun i => scalarDyadicHeight j/4 ≤ |z i| ∧ |z i| ≤ 3*scalarDyadicHeight j), |z i|^p
    let F := ∑ i, |z i|^p
    let B := fun q j => L*(scalarDyadicResolution q)^(-a)*
      ((scalarDyadicHeight j)^(p/2-1-a)*Real.sqrt (E j))
    (∀ j ∈ range m, |∑ i, chi i*f j (x 0 j i)| ≤ B 0 j) →
    (∀ q < v, ∀ j ∈ range m,
      |∑ i, chi i*(f j (x (q+1) j i)-f j (x q j i))| ≤ B (q+1) j) →
    (∀ j ∈ range m, |∑ i, chi i*(f j (z i)-f j (x v j i))| ≤ eps*E j) →
    |∑ i, chi i*(∑ j ∈ range m, f j (z i))| ≤
      (L*(256:ℝ)^a)*(((2:ℝ)^a)^(v+1)/((2:ℝ)^a-1))*
        Real.sqrt ((1/(1-((2:ℝ)^(-(p/2-1-a)))^2))*(4*F))+eps*(4*F) := by
  classical
  intro E F B h0 hs hr
  let A := fun (q j : ℕ) => ∑ i, chi i*f j (x q j i)
  let D := fun (q j : ℕ) => A q j - if q = 0 then 0 else A (q-1) j
  let R := fun j => ∑ i, chi i*(f j (z i)-f j (x v j i))
  have hd (q : ℕ) (hq : q ∈ range (v+1)) (j : ℕ) (hj : j ∈ range m) :
      |D q j| ≤ B q j := by
    cases q with
    | zero => simpa only [D,if_true,sub_zero] using (show |A 0 j| ≤ B 0 j from h0 j hj)
    | succ q =>
      have hq' := mem_range.mp hq
      have h := hs q (by omega) j hj
      simp only [mul_sub,sum_sub_distrib] at h
      simpa only [D,A,Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using h
  have htel (j : ℕ) (q : ℕ) : (∑ k ∈ range (q+1), D k j) = A q j := by
    induction q with
    | zero => simp [D]
    | succ q ih =>
      rw [sum_range_succ,ih]
      simp only [D,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
      ring
  have hid : (∑ q ∈ range (v+1), ∑ j ∈ range m, D q j)+(∑ j ∈ range m, R j) =
      ∑ i, chi i*(∑ j ∈ range m, f j (z i)) := by
    rw [sum_comm, ← sum_add_distrib]
    simp_rw [htel]
    simp only [A,R,mul_sub,sum_sub_distrib, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    ring
  have h := rooted_dyadic_moment_discrepancy_sum_scalar z p a (p/2-1-a) L eps v m R D
    ha hk hL heps hd hr
  rw [hid] at h
  exact h

#print axioms colored_band_sum


/-- Terminal error charged only on the enlarged band. -/
theorem terminal_band_error {I : Type*} [Fintype I] (chi z x : I → ℝ)
    (f : ℝ → ℝ) (t p J tau : ℝ) (ht : 0 < t) (hp : 0 < p)
    (hJ : 0 ≤ J) (htau : 0 ≤ tau) (hs : tau ≤ 1/4)
    (hc : ∀ i, |chi i| ≤ 1) (hx : ∀ i, |x i-z i| ≤ tau*t)
    (hf : ∀ q, f q ≠ 0 → t/2 ≤ |q| ∧ |q| ≤ 2*t)
    (hl : ∀ q r, |f q-f r| ≤ J*t^(p-1)*|q-r|) :
    |∑ i, chi i*(f (z i)-f (x i))| ≤
      J*tau*(4:ℝ)^p*(∑ i ∈ univ.filter (fun i => t/4 ≤ |z i| ∧ |z i| ≤ 3*t), |z i|^p) := by
  classical
  let H := univ.filter (fun i => t/4 ≤ |z i| ∧ |z i| ≤ 3*t)
  let g := fun i => chi i*(f (z i)-f (x i))
  have he : (∑ i ∈ H, g i) = ∑ i, g i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hi'
    have hsmall : |x i-z i| ≤ t/4 := (hx i).trans (by
      have h := mul_le_mul_of_nonneg_right hs ht.le
      linarith only [h])
    have hz : f (z i)-f (x i) = 0 := by
      by_contra h
      exact hi' (mem_filter.mpr ⟨hi,paired_nonzero_height f (z i) (z i) (x i) t
        (by rw [sub_self,abs_zero]; positivity) hsmall hf h⟩)
    exact mul_eq_zero_of_right _ hz
  change |∑ i, g i| ≤ J*tau*(4:ℝ)^p*(∑ i ∈ H, |z i|^p)
  rw [← he,mul_sum]
  apply le_trans (show |∑ i ∈ H, g i| ≤ ∑ i ∈ H, |g i| by
    simpa only [Real.norm_eq_abs] using norm_sum_le H g)
  apply sum_le_sum
  intro i hi
  have hzi := (mem_filter.mp hi).2.1
  have ht1 : t^(p-1)*t = t^p := by
    calc
      _ = t^(p-1)*t^(1:ℝ) := by rw [Real.rpow_one]
      _ = t^p := by rw [← Real.rpow_add ht]; congr 1; ring
  have hpow := Real.rpow_le_rpow ht.le (show t ≤ 4*|z i| by linarith only [hzi]) hp.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (abs_nonneg _)] at hpow
  dsimp [g]
  rw [abs_mul]
  calc
    _ ≤ 1*(J*t^(p-1)*|z i-x i|) :=
      mul_le_mul (hc i) (hl _ _) (abs_nonneg _) zero_le_one
    _ ≤ J*t^(p-1)*(tau*t) := by
      rw [one_mul,abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hx i) (by positivity)
    _ = J*tau*(t^(p-1)*t) := by ring
    _ ≤ J*tau*((4:ℝ)^p*|z i|^p) := by
      rw [ht1]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

#print axioms terminal_band_error

theorem colored_band_sum_localized {I : Type*} [Fintype I]
    (chi z : I → ℝ) (f : ℕ → ℝ → ℝ) (x : ℕ → ℕ → I → ℝ)
    (p a L J : ℝ) (v m : ℕ)
    (ha : 0 < a) (hk : 0 < p/2-1-a) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hc : ∀ i, |chi i| ≤ 1)
    (hx : ∀ j ∈ range m, ∀ i, |x v j i-z i| ≤ scalarDyadicResolution v*scalarDyadicHeight j)
    (hf : ∀ j ∈ range m, ∀ q, f j q ≠ 0 → scalarDyadicHeight j/2 ≤ |q| ∧ |q| ≤ 2*scalarDyadicHeight j)
    (hl : ∀ j ∈ range m, ∀ q r, |f j q-f j r| ≤ J*(scalarDyadicHeight j)^(p-1)*|q-r|) :
    let E := fun j => ∑ i ∈ univ.filter
      (fun i => scalarDyadicHeight j/4 ≤ |z i| ∧ |z i| ≤ 3*scalarDyadicHeight j), |z i|^p
    let F := ∑ i, |z i|^p
    let B := fun q j => L*(scalarDyadicResolution q)^(-a)*
      ((scalarDyadicHeight j)^(p/2-1-a)*Real.sqrt (E j))
    (∀ j ∈ range m, |∑ i, chi i*f j (x 0 j i)| ≤ B 0 j) →
    (∀ q < v, ∀ j ∈ range m,
      |∑ i, chi i*(f j (x (q+1) j i)-f j (x q j i))| ≤ B (q+1) j) →
    |∑ i, chi i*(∑ j ∈ range m, f j (z i))| ≤
      (L*(256:ℝ)^a)*(((2:ℝ)^a)^(v+1)/((2:ℝ)^a-1))*
        Real.sqrt ((1/(1-((2:ℝ)^(-(p/2-1-a)))^2))*(4*F))+J*scalarDyadicResolution v*(4:ℝ)^p*(4*F) := by
  intro E F B h0 hs
  have htau : 0 < scalarDyadicResolution v := by unfold scalarDyadicResolution; positivity
  have hsmall : scalarDyadicResolution v ≤ 1/4 := by
    unfold scalarDyadicResolution
    have h : 1 ≤ (2:ℝ)^v := one_le_pow₀ (by norm_num)
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [h])
  exact colored_band_sum chi z f x p a L (J*scalarDyadicResolution v*(4:ℝ)^p) v m
    ha hk hL (by positivity) h0 hs (fun j hj =>
      terminal_band_error chi z (x v j) (f j) (scalarDyadicHeight j) p J (scalarDyadicResolution v)
        (by unfold scalarDyadicHeight; positivity) (by linarith only [ha,hk]) hJ htau.le hsmall
        hc (hx j hj) (hf j hj) (hl j hj))

#print axioms colored_band_sum_localized


/-- A tent of height t, raised to p. Differences of successive tents
are supported on the enlarged dyadic annuli. -/
noncomputable def cutoff (p : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (min |x| (max 0 (2*scalarDyadicHeight j-|x|)))^p

noncomputable def powerBand (p : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  cutoff p j x - cutoff p (j+1) x

theorem cutoff_bounds (p : ℝ) (j : ℕ) (x : ℝ) (hp : 0 < p) :
    0 ≤ cutoff p j x ∧ cutoff p j x ≤ (scalarDyadicHeight j)^p := by
  have ht : 0 < scalarDyadicHeight j := by unfold scalarDyadicHeight; positivity
  have h := le_min (abs_nonneg x) (le_max_left 0 (2*scalarDyadicHeight j-|x|))
  refine ⟨Real.rpow_nonneg h _,Real.rpow_le_rpow h ?_ hp.le⟩
  rcases le_total |x| (scalarDyadicHeight j) with hx | hx
  · exact (min_le_left _ _).trans hx
  · exact (min_le_right _ _).trans (max_le ht.le (by linarith only [hx]))

theorem cutoff_inner (p : ℝ) (j : ℕ) (x : ℝ) (hx : |x| ≤ scalarDyadicHeight j) :
    cutoff p j x = |x|^p := by
  unfold cutoff
  rw [min_eq_left ((show |x| ≤ 2*scalarDyadicHeight j-|x| by linarith only [hx]).trans
    (le_max_right _ _))]

theorem cutoff_outer (p : ℝ) (j : ℕ) (x : ℝ) (hp : 0 < p)
    (hx : 2*scalarDyadicHeight j ≤ |x|) : cutoff p j x = 0 := by
  unfold cutoff
  rw [max_eq_left (sub_nonpos.mpr hx),min_eq_right (abs_nonneg x),Real.zero_rpow hp.ne']

theorem power_band_support (p : ℝ) (j : ℕ) (hp : 0 < p) (x : ℝ)
    (hx : powerBand p j x ≠ 0) :
    scalarDyadicHeight j/2 ≤ |x| ∧ |x| ≤ 2*scalarDyadicHeight j := by
  have he : scalarDyadicHeight (j+1) = scalarDyadicHeight j/2 := by
    unfold scalarDyadicHeight
    rw [pow_succ]; ring
  have ht : 0 < scalarDyadicHeight j := by unfold scalarDyadicHeight; positivity
  unfold powerBand at hx
  constructor
  · by_contra! h
    exact hx (sub_eq_zero.mpr ((cutoff_inner p j x (by linarith only [h,ht])).trans
      (cutoff_inner p (j+1) x (by linarith only [h,he])).symm))
  · by_contra! h
    exact hx (sub_eq_zero.mpr ((cutoff_outer p j x hp h.le).trans
      (cutoff_outer p (j+1) x hp (by linarith only [h,he,ht])).symm))

theorem power_band_amplitude (p : ℝ) (j : ℕ) (hp : 0 < p) (x : ℝ) :
    |powerBand p j x| ≤ (2*scalarDyadicHeight j)^p := by
  have ht : 0 < scalarDyadicHeight j := by unfold scalarDyadicHeight; positivity
  have he : scalarDyadicHeight (j+1) = scalarDyadicHeight j/2 := by
    unfold scalarDyadicHeight
    rw [pow_succ]; ring
  obtain ⟨h0,h1⟩ := cutoff_bounds p j x hp
  obtain ⟨h2,h3⟩ := cutoff_bounds p (j+1) x hp
  have ha := h1.trans (Real.rpow_le_rpow ht.le (show scalarDyadicHeight j ≤
    2*scalarDyadicHeight j by linarith only [ht]) hp.le)
  rw [he] at h3
  have hb := h3.trans (Real.rpow_le_rpow (by positivity) (show scalarDyadicHeight j/2 ≤
    2*scalarDyadicHeight j by linarith only [ht]) hp.le)
  unfold powerBand
  exact abs_le.mpr ⟨by linarith only [hb,h0],by linarith only [ha,h2]⟩

theorem power_band_reconstruction (p x : ℝ) (hx : |x| ≤ 1) (m : ℕ) :
    (∑ j ∈ range m, powerBand p j x) + cutoff p m x = |x|^p := by
  induction m with
  | zero =>
    rw [sum_range_zero,zero_add]
    exact cutoff_inner p 0 x (by simpa [scalarDyadicHeight] using hx)
  | succ m ih =>
    rw [sum_range_succ]
    unfold powerBand at *
    linarith only [ih]

theorem cutoff_tail {I : Type*} [Fintype I] (chi z : I → ℝ) (p : ℝ)
    (hp : 0 < p) (hc : ∀ i, |chi i| ≤ 1) (m : ℕ) :
    |∑ i, chi i*cutoff p m (z i)| ≤ (Fintype.card I:ℝ)*(scalarDyadicHeight m)^p := by
  calc
    _ ≤ ∑ i, |chi i*cutoff p m (z i)| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le univ (fun i => chi i*cutoff p m (z i))
    _ ≤ ∑ _i : I, (scalarDyadicHeight m)^p := by
      apply sum_le_sum
      intro i _
      obtain ⟨h0,h1⟩ := cutoff_bounds p m (z i) hp
      rw [abs_mul,abs_of_nonneg h0]
      exact (mul_le_mul_of_nonneg_right (hc i) h0).trans (by rw [one_mul]; exact h1)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem moment_full {I : Type*} [Fintype I]
    (chi z : I → ℝ) (x : ℕ → ℕ → I → ℝ)
    (p a L J : ℝ) (v m : ℕ)
    (ha : 0 < a) (hk : 0 < p/2-1-a) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hc : ∀ i, |chi i| ≤ 1)
    (hx : ∀ j ∈ range m, ∀ i, |x v j i-z i| ≤ scalarDyadicResolution v*scalarDyadicHeight j)
    (hz : ∀ i, |z i| ≤ 1)
    (hl : ∀ j ∈ range m, ∀ q r, |powerBand p j q-powerBand p j r| ≤ J*(scalarDyadicHeight j)^(p-1)*|q-r|) :
    let E := fun j => ∑ i ∈ univ.filter
      (fun i => scalarDyadicHeight j/4 ≤ |z i| ∧ |z i| ≤ 3*scalarDyadicHeight j), |z i|^p
    let F := ∑ i, |z i|^p
    let B := fun q j => L*(scalarDyadicResolution q)^(-a)*
      ((scalarDyadicHeight j)^(p/2-1-a)*Real.sqrt (E j))
    (∀ j ∈ range m, |∑ i, chi i*powerBand p j (x 0 j i)| ≤ B 0 j) →
    (∀ q < v, ∀ j ∈ range m,
      |∑ i, chi i*(powerBand p j (x (q+1) j i)-powerBand p j (x q j i))| ≤ B (q+1) j) →
    |∑ i, chi i*(|z i|^p)| ≤
      (L*(256:ℝ)^a)*(((2:ℝ)^a)^(v+1)/((2:ℝ)^a-1))*
        Real.sqrt ((1/(1-((2:ℝ)^(-(p/2-1-a)))^2))*(4*F))+J*scalarDyadicResolution v*(4:ℝ)^p*(4*F)+(Fintype.card I:ℝ)*(scalarDyadicHeight m)^p := by
  intro E F B h0 hs
  have hp : 0 < p := by linarith only [ha,hk]
  have h := colored_band_sum_localized chi z (powerBand p) x p a L J v m ha hk hL hJ
    hc hx (fun j _ => power_band_support p j hp) hl h0 hs
  have he : (∑ i, chi i*(|z i|^p)) =
      (∑ i, chi i*(∑ j ∈ range m, powerBand p j (z i))) + ∑ i, chi i*cutoff p m (z i) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_add,power_band_reconstruction p (z i) (hz i)]
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add h (cutoff_tail chi z p hp hc m))

#print axioms cutoff_bounds
#print axioms cutoff_inner
#print axioms cutoff_outer
#print axioms power_band_support
#print axioms power_band_amplitude
#print axioms power_band_reconstruction
#print axioms cutoff_tail
#print axioms moment_full


/-- The logarithmic loss is absorbed by an arbitrarily small positive power.
The constant is explicit and independent of the number of rows. -/
theorem moment_log_absorption (W b : ℝ) (hW : 1 ≤ W) (hb : 0 < b) :
    1+Real.log (2+W) ≤ (1+Real.log 3+1/b)*W^b := by
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hP : 1 ≤ W^b := (Real.rpow_zero W).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le hW hb.le)
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hW0 b)
  rw [Real.log_rpow hW0] at hlog
  have hlogW : Real.log W ≤ W^b/b := by
    apply (le_div_iff₀ hb).2
    linarith only [hlog]
  have h3 : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  have hbound := Real.log_le_log (show 0 < 2+W by positivity)
    (show 2+W ≤ 3*W by linarith only [hW])
  rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hW0.ne'] at hbound
  calc
    _ ≤ 1+Real.log 3+W^b/b := by linarith only [hbound,hlogW]
    _ ≤ (1+Real.log 3)*W^b+W^b/b := by
      have h := mul_le_mul_of_nonneg_left hP (show 0 ≤ 1+Real.log 3 by linarith)
      linarith only [h]
    _ = _ := by ring

/-- Choose a dyadic scale with the correct power of W, without assuming a
rounding estimate for the logarithm. -/
theorem dyadic_power_bracket (W b : ℝ) (hW : 1 ≤ W) (hb : 0 < b) :
    ∃ v : ℕ, W^b ≤ (2:ℝ)^v ∧ (2:ℝ)^v ≤ 2*W^b := by
  classical
  have hP : 1 ≤ W^b := (Real.rpow_zero W).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le hW hb.le)
  have hpow (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
      linarith only [ih,hn]
  have he : ∃ n : ℕ, W^b ≤ (2:ℝ)^n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (W^b)
    exact ⟨n,hn.le.trans ((le_add_of_nonneg_right zero_le_one).trans (hpow n))⟩
  let v := Nat.find he
  refine ⟨v,Nat.find_spec he,?_⟩
  cases hv : v with
  | zero => simpa only [pow_zero] using (show (1:ℝ) ≤ 2*W^b by linarith)
  | succ n =>
    have hnot : ¬ W^b ≤ (2:ℝ)^n := by
      intro h
      have hh : v ≤ n := Nat.find_min' he h
      omega
    rw [pow_succ]
    have h := lt_of_not_ge hnot
    linarith only [h]

/-- Scalar normalization of the Section 5 discrepancy on F=W. The parameter
b is 1/(2+sigma); the strict inequality 2a<sigma gives the positive
logarithmic absorption exponent delta. -/
theorem finest_mesh_moment_absorption (a b W C J : ℝ) (v : ℕ)
    (ha : 0 < a) (_hb : 0 < b) (hW : 1 ≤ W)
    (hd : 0 < 1-2*b*(1+a)) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hv : W^b ≤ (2:ℝ)^v) (hv' : (2:ℝ)^v ≤ 2*W^b) :
    let delta := 1-2*b*(1+a)
    C*(scalarDyadicResolution v)^(-a)*Real.sqrt (W*(1+Real.log (2+W)))+
      J*scalarDyadicResolution v*W ≤
    (C*(512:ℝ)^a*Real.sqrt (1+Real.log 3+1/delta)+J/256)*W^(1-b) := by
  intro delta
  have hd0 : 0 < delta := hd
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  let Q := 1+Real.log (3:ℝ)+1/delta
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    have h := Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
    positivity
  have hlog : 1+Real.log (2+W) ≤ Q*W^delta :=
    moment_log_absorption W delta hW hd0
  have hs : Real.sqrt (W*(1+Real.log (2+W))) ≤
      Real.sqrt Q*W^((1+delta)/2) := by
    have h := mul_le_mul_of_nonneg_left hlog hW0.le
    have hpow : W*W^delta = W^(1+delta) := by
      calc
        _ = W^(1:ℝ)*W^delta := by rw [Real.rpow_one]
        _ = _ := (Real.rpow_add hW0 _ _).symm
    have hsq : (W^((1+delta)/2))^2 = W^(1+delta) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hW0.le]
      congr 1
      ring
    calc
      _ ≤ Real.sqrt (W*(Q*W^delta)) := Real.sqrt_le_sqrt h
      _ = Real.sqrt (Q*W^(1+delta)) := by congr 1; rw [← hpow]; ring
      _ = _ := by rw [Real.sqrt_mul hQ,← hsq,Real.sqrt_sq (Real.rpow_nonneg hW0.le _)]
  have hm : (scalarDyadicResolution v)^(-a) ≤ (512:ℝ)^a*W^(b*a) := by
    have he : (scalarDyadicResolution v)^(-a) = (256*(2:ℝ)^v)^a := by
      unfold scalarDyadicResolution
      rw [Real.div_rpow zero_le_one (by positivity),Real.one_rpow,
        Real.rpow_neg (by positivity : 0 ≤ 256*(2:ℝ)^v),one_div,inv_inv]
    rw [he]
    calc
      _ ≤ (512*W^b)^a := Real.rpow_le_rpow (by positivity)
        (by linarith only [hv']) ha.le
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 512)
        (Real.rpow_nonneg hW0.le _),← Real.rpow_mul hW0.le]
  have he : b*a+(1+delta)/2 = 1-b := by dsimp [delta]; ring
  have hmain : C*(scalarDyadicResolution v)^(-a)*Real.sqrt (W*(1+Real.log (2+W))) ≤
      C*(512:ℝ)^a*Real.sqrt Q*W^(1-b) := by
    calc
      _ ≤ C*((512:ℝ)^a*W^(b*a))*(Real.sqrt Q*W^((1+delta)/2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm hC) hs (Real.sqrt_nonneg _)
          (by positivity)
      _ = C*(512:ℝ)^a*Real.sqrt Q*(W^(b*a)*W^((1+delta)/2)) := by ring
      _ = _ := by rw [← Real.rpow_add hW0,he]
  have htau : scalarDyadicResolution v ≤ 1/(256*W^b) := by
    unfold scalarDyadicResolution
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left hv (by norm_num))
  have hterm : J*scalarDyadicResolution v*W ≤ (J/256)*W^(1-b) := by
    calc
      _ ≤ J*(1/(256*W^b))*W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htau hJ) hW0.le
      _ = (J/256)*(W/W^b) := by
        field_simp [(Real.rpow_pos_of_pos hW0 b).ne']
      _ = _ := by
        congr 1
        rw [show W/W^b = W^(1:ℝ)/W^b by rw [Real.rpow_one],
          ← Real.rpow_sub hW0]
  calc
    _ ≤ C*(512:ℝ)^a*Real.sqrt Q*W^(1-b)+(J/256)*W^(1-b) :=
      add_le_add hmain hterm
    _ = _ := by dsimp [Q]; ring

#print axioms moment_log_absorption
#print axioms dyadic_power_bracket
#print axioms finest_mesh_moment_absorption

/-- The resolution can be selected from W alone, uniformly in the tests,
and division by the normalized moment gives exactly the required exponent. -/
theorem choose_relative_discrepancy_scale (a sigma W C J : ℝ)
    (ha : 0 < a) (hs : 2*a < sigma) (hW : 1 ≤ W)
    (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    let b := 1/(2+sigma)
    let delta := 1-2*b*(1+a)
    ∃ v : ℕ, (C*(scalarDyadicResolution v)^(-a)*
      Real.sqrt (W*(1+Real.log (2+W)))+J*scalarDyadicResolution v*W)/W ≤
      (C*(512:ℝ)^a*Real.sqrt (1+Real.log 3+1/delta)+J/256)*W^(-b) := by
  intro b delta
  have hden : 0 < 2+sigma := by linarith only [ha,hs]
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : 0 < delta := by
    have h : 2*(1+a)/(2+sigma) < 1 :=
      (div_lt_iff₀ hden).2 (by linarith only [hs])
    have he : 2*b*(1+a) = 2*(1+a)/(2+sigma) := by dsimp [b]; ring
    dsimp [delta]
    rw [he]
    linarith only [h]
  obtain ⟨v,hv,hv'⟩ := dyadic_power_bracket W b hW hb
  refine ⟨v,?_⟩
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have h := finest_mesh_moment_absorption a b W C J v ha hb hW hd hC hJ hv hv'
  apply (div_le_iff₀ hW0).2
  refine h.trans_eq ?_
  have he : W^(1-b) = W^(-b)*W := by
    calc
      _ = W^(-b+1) := by congr 1; ring
      _ = W^(-b)*W^(1:ℝ) := Real.rpow_add hW0 _ _
      _ = _ := by rw [Real.rpow_one]
  rw [he]
  ring

#print axioms choose_relative_discrepancy_scale


theorem cutoff_power_slope (p x y t : ℝ) (hp : 1 < p) (hy : 0 ≤ y)
    (hyx : y ≤ x) (hxt : x ≤ t) :
    x^p-y^p ≤ (⌈p⌉₊:ℝ)*t^(p-1)*(x-y) := by
  have hx := hy.trans hyx
  have hp0 := zero_lt_one.trans hp
  rcases hx.eq_or_lt with he | h
  · have hy' : y = 0 := by linarith only [hy,hyx,he]
    rw [← he,hy',sub_self,sub_self,mul_zero]
  let r := y/x
  have hr : 0 ≤ r := div_nonneg hy h.le
  have hr1 : r ≤ 1 := (div_le_iff₀ h).2 (by simpa only [one_mul] using hyx)
  have hn (n : ℕ) : 1-r^n ≤ (n:ℝ)*(1-r) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      have he := mul_nonneg (sub_nonneg.mpr (show r^n ≤ 1 from pow_le_one₀ hr hr1)) (sub_nonneg.mpr hr1)
      nlinarith only [he,ih]
  have hpow : r^⌈p⌉₊ ≤ r^p := by
    rcases hr.eq_or_lt with h0 | h0
    · have hn0 : 0 < ⌈p⌉₊ := Nat.ceil_pos.mpr hp0
      rw [← h0,zero_pow hn0.ne',Real.zero_rpow hp0.ne']
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge h0 hr1 (Nat.le_ceil p)
  have hdiff : 1-r^p ≤ (⌈p⌉₊:ℝ)*(1-r) := (sub_le_sub_left hpow 1).trans (hn _)
  have hmul : x*r = y := by dsimp [r]; field_simp
  have he : x^p = x^(p-1)*x := by rw [Real.rpow_sub h,Real.rpow_one,div_mul_cancel₀ _ h.ne']
  calc
    _ = x^p*(1-r^p) := by rw [mul_sub,mul_one,← Real.mul_rpow h.le hr,hmul]
    _ ≤ x^p*((⌈p⌉₊:ℝ)*(1-r)) := mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg h.le _)
    _ = (⌈p⌉₊:ℝ)*x^(p-1)*(x-x*r) := by rw [he]; ring
    _ = (⌈p⌉₊:ℝ)*x^(p-1)*(x-y) := by rw [hmul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h.le hxt (sub_nonneg.mpr hp.le)) (Nat.cast_nonneg _)) (sub_nonneg.mpr hyx)

theorem cutoff_lipschitz (p : ℝ) (hp : 1 < p) (j : ℕ) (x y : ℝ) :
    |cutoff p j x-cutoff p j y| ≤ (⌈p⌉₊:ℝ)*(scalarDyadicHeight j)^(p-1)*|x-y| := by
  let t := scalarDyadicHeight j
  let g := fun z : ℝ => min |z| (max 0 (2*t-|z|))
  have ht : 0 < t := by dsimp [t,scalarDyadicHeight]; positivity
  have h0 (z : ℝ) : 0 ≤ g z := le_min (abs_nonneg _) (le_max_left _ _)
  have h1 (z : ℝ) : g z ≤ t := by
    rcases le_total |z| t with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (max_le ht.le (by linarith only [h]))
  have hstep (z w : ℝ) : cutoff p j z-cutoff p j w ≤ (⌈p⌉₊:ℝ)*t^(p-1)*|z-w| := by
    change (g z)^p-(g w)^p ≤ _
    rcases le_total (g z) (g w) with h | h
    · exact (sub_nonpos.mpr (Real.rpow_le_rpow (h0 z) h (zero_le_one.trans hp.le))).trans
        (by positivity)
    have hg : g z-g w ≤ |z-w| := by
      have hab := abs_le.mp (abs_abs_sub_abs_le_abs_sub z w)
      have hzw := abs_nonneg (z-w)
      apply sub_le_iff_le_add.mpr
      dsimp [g]
      rw [add_min]
      apply le_min
      · exact (min_le_left _ _).trans (by linarith only [hab.2])
      · apply le_trans (min_le_right _ _)
        apply max_le
        · exact add_nonneg hzw (le_max_left _ _)
        · exact le_trans (by linarith only [hab.1] : 2*t-|z| ≤ |z-w|+(2*t-|w|))
            (add_le_add_left (le_max_right _ _) _)
    exact (cutoff_power_slope p (g z) (g w) t hp (h0 w) h (h1 z)).trans
      (mul_le_mul_of_nonneg_left hg (by positivity))
  refine abs_le.mpr ⟨?_,hstep x y⟩
  have h := hstep y x
  rw [abs_sub_comm y x] at h
  change -((⌈p⌉₊:ℝ)*t^(p-1)*|x-y|) ≤ _
  linarith only [h]

theorem power_band_lipschitz (p : ℝ) (hp : 1 < p) (j : ℕ) (x y : ℝ) :
    |powerBand p j x-powerBand p j y| ≤
      (2*(⌈p⌉₊:ℝ))*(scalarDyadicHeight j)^(p-1)*|x-y| := by
  have ht : scalarDyadicHeight (j+1) ≤ scalarDyadicHeight j := by
    unfold scalarDyadicHeight
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h := Real.rpow_le_rpow (by unfold scalarDyadicHeight; positivity) ht (sub_nonneg.mpr hp.le)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg ⌈p⌉₊ : 0 ≤ (⌈p⌉₊:ℝ))) (abs_nonneg (x-y))
  have h1 := abs_le.mp (cutoff_lipschitz p hp j x y)
  have h2 := abs_le.mp ((cutoff_lipschitz p hp (j+1) x y).trans hh)
  unfold powerBand
  exact abs_le.mpr ⟨by linarith only [h1.1,h2.2],by linarith only [h1.2,h2.1]⟩

theorem moment_full_explicit {I : Type*} [Fintype I]
    (chi z : I → ℝ) (x : ℕ → ℕ → I → ℝ)
    (p a L : ℝ) (v m : ℕ)
    (ha : 0 < a) (hk : 0 < p/2-1-a) (hL : 0 ≤ L)
    (hc : ∀ i, |chi i| ≤ 1)
    (hx : ∀ j ∈ range m, ∀ i, |x v j i-z i| ≤ scalarDyadicResolution v*scalarDyadicHeight j)
    (hz : ∀ i, |z i| ≤ 1) :
    let E := fun j => ∑ i ∈ univ.filter
      (fun i => scalarDyadicHeight j/4 ≤ |z i| ∧ |z i| ≤ 3*scalarDyadicHeight j), |z i|^p
    let F := ∑ i, |z i|^p
    let B := fun q j => L*(scalarDyadicResolution q)^(-a)*
      ((scalarDyadicHeight j)^(p/2-1-a)*Real.sqrt (E j))
    (∀ j ∈ range m, |∑ i, chi i*powerBand p j (x 0 j i)| ≤ B 0 j) →
    (∀ q < v, ∀ j ∈ range m,
      |∑ i, chi i*(powerBand p j (x (q+1) j i)-powerBand p j (x q j i))| ≤ B (q+1) j) →
    |∑ i, chi i*(|z i|^p)| ≤
      (L*(256:ℝ)^a)*(((2:ℝ)^a)^(v+1)/((2:ℝ)^a-1))*
        Real.sqrt ((1/(1-((2:ℝ)^(-(p/2-1-a)))^2))*(4*F))+ (2*(⌈p⌉₊:ℝ))*scalarDyadicResolution v*(4:ℝ)^p*(4*F)+(Fintype.card I:ℝ)*(scalarDyadicHeight m)^p := by
  exact moment_full chi z x p a L (2*(⌈p⌉₊:ℝ)) v m ha hk hL (by positivity)
    hc hx hz (fun j _ => power_band_lipschitz p (by linarith only [ha,hk]) j)

#print axioms cutoff_power_slope
#print axioms cutoff_lipschitz
#print axioms power_band_lipschitz
#print axioms moment_full_explicit


/-- A height cutoff depending only on the number of coordinates suffices.
In particular the cutoff can be fixed before choosing any test or coloring. -/
theorem finite_height_tail_bound (M : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    (M:ℝ)*(scalarDyadicHeight M)^p ≤ 1 := by
  have hpow (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
      linarith only [ih,hn]
  have h0 : 0 < scalarDyadicHeight M := by unfold scalarDyadicHeight; positivity
  have h1 : scalarDyadicHeight M ≤ 1 := by
    unfold scalarDyadicHeight
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^M)).2
    rw [one_mul]
    exact one_le_pow₀ (by norm_num)
  have h := Real.rpow_le_rpow_of_exponent_ge h0 h1 hp
  rw [Real.rpow_one] at h
  calc
    _ ≤ (M:ℝ)*scalarDyadicHeight M := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ ≤ 1 := by
      unfold scalarDyadicHeight
      rw [mul_one_div]
      apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^M)).2
      rw [one_mul]
      linarith only [hpow M]

/-- Rewrite the exact geometric bound in terms of the finest mesh.
All height and resolution constants are independent of W and M. -/
theorem moment_grid_coefficient (a k A W : ℝ) (v : ℕ)
    (_ha : 0 < a) (hk : 0 < k) (hW : 1 ≤ W) :
    let X := (2:ℝ)^a
    let r := (2:ℝ)^(-k)
    let H := 1+Real.log (2+W)
    ((A*Real.sqrt H)*(256:ℝ)^a)*(X^(v+1)/(X-1))*
      Real.sqrt ((1/(1-r^2))*(4*W)) =
    (A*(X/(X-1))*Real.sqrt (4/(1-r^2)))*
      (scalarDyadicResolution v)^(-a)*Real.sqrt (W*H) := by
  intro X r H
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hk)
  have hrr : r^2 < 1 := by
    have h := mul_nonneg hr0 (sub_nonneg.mpr hr1.le)
    nlinarith only [hr1,h]
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have h4 : 0 ≤ 4/(1-r^2) := div_nonneg (by norm_num) (sub_nonneg.mpr hrr.le)
  have he : (1/(1-r^2))*(4*W) = (4/(1-r^2))*W := by ring
  rw [he,Real.sqrt_mul h4,Real.sqrt_mul hW0,dyadic_resolution_negative_rpow_scalar,pow_succ]
  change _ = A*(X/(X-1))*Real.sqrt (4/(1-r^2))*((256:ℝ)^a*X^v)*
    (Real.sqrt W*Real.sqrt H)
  ring

/-- On the level F=W, the finite grid yields the desired relative error.
The resolutions and the truncation height do not depend on the test.
The outstanding hypotheses are exactly the common coloring and the
realized grid estimates (not a bound on the final moment). -/
theorem normalized_moment_grid_bound {I : Type*} [Fintype I]
    (p a sigma W A : ℝ)
    (ha : 0 < a) (hk : 0 < p/2-1-a) (hs : 2*a < sigma)
    (hW : 1 ≤ W) (hA : 0 ≤ A) :
    let m := Fintype.card I
    let b := 1/(2+sigma)
    let delta := 1-2*b*(1+a)
    let H := 1+Real.log (2+W)
    let X := (2:ℝ)^a
    let r := (2:ℝ)^(-(p/2-1-a))
    let C := A*(X/(X-1))*Real.sqrt (4/(1-r^2))
    let J := 8*(⌈p⌉₊:ℝ)*(4:ℝ)^p
    ∃ v : ℕ, ∀ (chi z : I → ℝ) (x : ℕ → ℕ → I → ℝ),
      (∀ i, |chi i| ≤ 1) →
      (∀ i, |z i| ≤ 1) →
      (∑ i, |z i|^p) = W →
      (∀ j ∈ range m, ∀ i, |x v j i-z i| ≤ scalarDyadicResolution v*scalarDyadicHeight j) →
      let E := fun j => ∑ i ∈ univ.filter
        (fun i => scalarDyadicHeight j/4 ≤ |z i| ∧ |z i| ≤ 3*scalarDyadicHeight j), |z i|^p
      let B := fun q j => (A*Real.sqrt H)*(scalarDyadicResolution q)^(-a)*
        ((scalarDyadicHeight j)^(p/2-1-a)*Real.sqrt (E j))
      (∀ j ∈ range m, |∑ i, chi i*powerBand p j (x 0 j i)| ≤ B 0 j) →
      (∀ q < v, ∀ j ∈ range m,
        |∑ i, chi i*(powerBand p j (x (q+1) j i)-powerBand p j (x q j i))| ≤ B (q+1) j) →
      |∑ i, chi i*|z i|^p|/W ≤
        (C*(512:ℝ)^a*Real.sqrt (1+Real.log 3+1/delta)+J/256+1)*W^(-b) := by
  intro m b delta H X r C J
  have hX : 1 < X := Real.one_lt_rpow (by norm_num) ha
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg hA (div_nonneg (zero_lt_one.trans hX).le
      (sub_nonneg.mpr hX.le))) (Real.sqrt_nonneg _)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hden : 0 < 2+sigma := by linarith only [ha,hs]
  have hb1 : b ≤ 1 := by
    dsimp [b]
    apply (div_le_iff₀ hden).2
    linarith only [ha,hs]
  obtain ⟨v,hv⟩ := choose_relative_discrepancy_scale a sigma W C J ha hs hW hC hJ
  refine ⟨v,?_⟩
  intro chi z x hc hz hF hx E B h0 hstep
  have h := moment_full_explicit chi z x p a (A*Real.sqrt H) v m ha hk
    (mul_nonneg hA (Real.sqrt_nonneg _)) hc hx hz h0 hstep
  rw [hF] at h
  have hcoef := moment_grid_coefficient a (p/2-1-a) A W v ha hk hW
  change ((A*Real.sqrt H)*(256:ℝ)^a)*(X^(v+1)/(X-1))*
      Real.sqrt ((1/(1-r^2))*(4*W)) =
      C*(scalarDyadicResolution v)^(-a)*Real.sqrt (W*H) at hcoef
  rw [hcoef] at h
  have hterm : (2*(⌈p⌉₊:ℝ))*scalarDyadicResolution v*(4:ℝ)^p*(4*W) =
      J*scalarDyadicResolution v*W := by dsimp [J]; ring
  rw [hterm] at h
  let T := C*(scalarDyadicResolution v)^(-a)*Real.sqrt (W*H)+J*scalarDyadicResolution v*W
  have ht : |∑ i, chi i*|z i|^p| ≤ T+1 :=
    h.trans (add_le_add_left (finite_height_tail_bound m p (by linarith only [ha,hk])) T)
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hone : 1/W ≤ W^(-b) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hW (show (-1:ℝ) ≤ -b by linarith only [hb1])
    simpa only [Real.rpow_neg_one,one_div] using hh
  calc
    _ ≤ (T+1)/W := div_le_div_of_nonneg_right ht hW0.le
    _ = T/W+1/W := add_div _ _ _
    _ ≤ (C*(512:ℝ)^a*Real.sqrt (1+Real.log 3+1/delta)+J/256)*W^(-b)+W^(-b) :=
      add_le_add hv hone
    _ = _ := by ring

#print axioms finite_height_tail_bound
#print axioms moment_grid_coefficient
#print axioms normalized_moment_grid_bound

end BandSum

end PTPaired
