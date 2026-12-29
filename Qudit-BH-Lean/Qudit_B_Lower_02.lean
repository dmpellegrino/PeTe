import Qudit_V10_MainTheorem
namespace QuditMainIntegration
open Classical QuditExponentSelection QuditExponentDeduction QuditMatrixLeft QuditAmplification QuditLemma31.HS
noncomputable section
open scoped BigOperators
attribute [local instance 10000] decEqUniform
set_option maxHeartbeats 150000
variable {d N h : ℕ}

/-- A flat family supported on M indices. -/
theorem flatPower {ι : Type*} (f : ι → ℂ) [Fintype ι] (s : Finset ι)
    (hd : 0 < d) {M : ℝ} (hM : 0 < M) (hc : (s.card : ℝ) = M)
    (hin : ∀ i ∈ s, ‖f i‖ = M ^ (-1/2 : ℝ))
    (hout : ∀ i ∉ s, f i = 0) :
    (∑ i, ‖f i‖ ^ (2*(d:ℝ)/(d+1))) ^ (((d:ℝ)+1)/(2*d)) =
      M ^ (1/(2*(d:ℝ))) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by
    rw [hout i hi, norm_zero, Real.zero_rpow (by positivity)])]
  rw [Finset.sum_congr rfl (fun i hi => congrArg (fun x : ℝ => x ^ (2*(d:ℝ)/(d+1))) (hin i hi)),
    Finset.sum_const, nsmul_eq_mul, hc]
  dsimp only
  rw [← Real.rpow_mul hM.le]
  conv_lhs => lhs; lhs; rw [← Real.rpow_one M]
  rw [← Real.rpow_add hM, ← Real.rpow_mul hM.le]
  congr 1
  have hpos : (d:ℝ)+1 ≠ 0 := by positivity
  field_simp [hpos]
  ring_nf

/-- Distinct old labels and independent choices at each occupied site. -/
def expandLabel {q : ℕ} (a : Fin d → Fin q) (b : Fin d → Fin h) :
    Fin d → Fin q × Fin h := fun i => (a i,b i)

theorem countExpanded {q : ℕ} (a : Fin N ↪ (Fin d → Fin q)) (h : ℕ) :
    (Finset.univ.image (fun x : Fin N × (Fin d → Fin h) =>
      expandLabel (a x.1) x.2)).card = N*h^d := by
  rw [Finset.card_image_of_injective]
  · simp
  intro x y he
  exact Prod.ext (a.injective (funext fun i => congrArg Prod.fst (congrFun he i)))
    (funext fun i => congrArg Prod.snd (congrFun he i))

#print axioms flatPower
#print axioms countExpanded

theorem expansionPower {q h : ℝ} (hq : 0 < q) (hh : 0 < h) (hd : 0 < d) :
    (q ^ ((d:ℝ)*(d+1)/2) * h^d) ^ (1/(2*(d:ℝ))) =
      q ^ (((d:ℝ)+1)/4) * Real.sqrt h := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hq.le,
    ← Real.rpow_natCast_mul hh.le, Real.sqrt_eq_rpow]
  congr 2 <;> field_simp <;> ring

#print axioms expansionPower

/-- Exact coefficient norm once the expanded support and moduli are known. -/
theorem flatCoefficientNorm {K n : ℕ} (X : LocalBasis K n) (T : Op (Fin n → Fin K))
    (s : Finset (DegreeWords (Fin n) (Alphabet K) d))
    {q h : ℝ} (hq : 0 < q) (hh : 0 < h) (hd : 0 < d)
    (hc : (s.card : ℝ) = q ^ ((d:ℝ)*(d+1)/2) * h^d)
    (hin : ∀ i ∈ s, ‖coeff X T i.val‖ = (s.card : ℝ) ^ (-1/2 : ℝ))
    (hout : ∀ i ∉ s, coeff X T i.val = 0) :
    coefficientNorm X T d = q ^ (((d:ℝ)+1)/4) * Real.sqrt h := by
  rw [← expansionPower hq hh hd, ← hc]
  have hcard : 0 < (s.card : ℝ) := by rw [hc]; positivity
  unfold coefficientNorm
  apply flatPower (fun i : DegreeWords (Fin n) (Alphabet K) d => coeff X T i.val) s hd hcard rfl
  · exact hin
  · exact hout

#print axioms flatCoefficientNorm

set_option maxHeartbeats 600000
theorem ratio_le_constant {K n : ℕ} (hK : 2 ≤ K) (hd : 0 < d) (hn : d ≤ n)
    (X : LocalBasis K n) (T : Op (Fin n → Fin K))
    (hX : BasisValid X) (ht : ExactDegree X T d) (hp : 0 < ‖T‖) :
    coefficientNorm X T d / ‖T‖ ≤ BHConstant K d := by
  letI : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le (by decide : 0 < 2) hK)
  rw [BHConstant, if_neg hd.ne']
  apply le_csSup
  · exact ⟨_, values_bounded K hK universalConstant universalConstant_pos.le
      (residual_of_weightedTerms384 K hK (weightedTerms_absolute K hK)) d hd⟩
  · exact Or.inr ⟨n,hn,X,T,hX,ht,hp,rfl⟩

theorem groupSize {K q : ℕ} (hk : 2 ≤ K) (hq : 0 < q) (h : q ≤ K) :
    (K:ℝ)/4 ≤ (((K^2-1)/q : ℕ) : ℝ) := by
  have hu : K-1 ≤ (K^2-1)/q := by
    apply (Nat.le_div_iff_mul_le hq).2
    calc
      _ ≤ (K-1)*K := Nat.mul_le_mul_left _ h
      _ ≤ K^2-1 := by rw [Nat.sub_mul,one_mul,pow_two]; exact Nat.sub_le_sub_left (le_trans (by decide : 1 ≤ 2) hk) _
  have hv : K ≤ 4*((K^2-1)/q) := by
    have h2 : 1 ≤ K-1 := Nat.le_sub_of_add_le hk
    calc
      K = K-1+1 := (Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hk)).symm
      _ ≤ (K-1)+(K-1) := Nat.add_le_add_left h2 _
      _ ≤ _ := by rw [← two_mul]; exact Nat.mul_le_mul (by decide) hu
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
  exact_mod_cast hv

theorem scalePower {a K q h : ℝ} (hd : 0 < d) (ha : 0 < a) (ha1 : a ≤ 1)
    (hk : 0 < K) (hq : a*K ≤ q) (hh : K/4 ≤ h) :
    (a/2)^d * K^(((d:ℝ)+3)/4) ≤ q^(((d:ℝ)+1)/4) * Real.sqrt h := by
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he : a^d ≤ a^(((d:ℝ)+1)/4) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith)
  have ht : (2:ℝ) ≤ 2^d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd
  have hs : Real.sqrt K / 2 ≤ Real.sqrt h := by
    have := Real.sqrt_le_sqrt hh
    rwa [Real.sqrt_div hk.le, show Real.sqrt 4 = 2 by norm_num] at this
  calc
    _ ≤ a^(((d:ℝ)+1)/4) / 2 * K^(((d:ℝ)+3)/4) := by
      rw [div_pow]
      exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) he (by norm_num) ht) (by positivity)
    _ = (a*K)^(((d:ℝ)+1)/4) * (Real.sqrt K/2) := by
      rw [Real.mul_rpow ha.le hk.le, Real.sqrt_eq_rpow,
        show ((d:ℝ)+3)/4 = ((d:ℝ)+1)/4 + 1/2 by ring, Real.rpow_add hk]
      ring
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow (by positivity) hq (by positivity)) hs
      (by positivity) (Real.rpow_nonneg (by linarith [mul_pos ha hk]) _)


/-- Reduction of the lower bound to a flat exact-degree witness. -/
theorem lower_of_flat {K n q : ℕ} {a D : ℝ} (hK : 2 ≤ K) (hd : 0 < d)
    (hn : d ≤ n) (ha : 0 < a) (ha1 : a ≤ 1) (hD : 0 < D)
    (hq : 0 < q) (hql : a*K ≤ q) (hqu : q ≤ K)
    (X : LocalBasis K n) (T : Op (Fin n → Fin K))
    (hX : BasisValid X) (ht : ExactDegree X T d) (hp : 0 < ‖T‖) (hu : ‖T‖ ≤ D^d)
    (s : Finset (DegreeWords (Fin n) (Alphabet K) d))
    (hc : (s.card : ℝ) = (q:ℝ) ^ ((d:ℝ)*(d+1)/2) * (((K^2-1)/q : ℕ):ℝ)^d)
    (hin : ∀ i ∈ s, ‖coeff X T i.val‖ = (s.card : ℝ) ^ (-1/2 : ℝ))
    (hout : ∀ i ∉ s, coeff X T i.val = 0) :
    (a/2/D)^d * (K:ℝ)^(((d:ℝ)+3)/4) ≤ BHConstant K d := by
  have hk : (0:ℝ) < K := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hK)
  have gh := groupSize hK hq hqu
  apply le_trans _ (ratio_le_constant hK hd hn X T hX ht hp)
  rw [flatCoefficientNorm X T s (by positivity : (0:ℝ) < q)
    (lt_of_lt_of_le (by positivity) gh) hd hc hin hout]
  rw [div_pow,mul_comm,← mul_div_assoc,mul_comm]
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) hp hu)
  exact div_le_div_of_nonneg_right (scalePower hd ha ha1 hk hql gh) (by positivity)

#print axioms ratio_le_constant
#print axioms groupSize
#print axioms scalePower
#print axioms lower_of_flat
end
end QuditMainIntegration
