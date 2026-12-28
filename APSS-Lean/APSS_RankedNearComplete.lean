import APSS_RankedNearConcrete

open MeasureTheory ProbabilityTheory GaussianMeasure Set
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 500000

/-- The concrete dyadic row sets in the near part of Theorem B. -/
def rankedNearRows {m : ℕ} (r : Fin m → ℝ) (t : ℝ) (k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => (2:ℝ)^k/(16*t) ≤ r i ∧ r i < 16*(2:ℝ)^k)

def rankedNearColumns {n N : ℕ} (level : Fin n → Fin N) (k : Fin N) : Finset (Fin n) :=
  Finset.univ.filter (fun j => level j = k)

/-- A row belongs to at most 256t dyadic rectangles, an elementary bound
which is sufficient because the norm assembly raises overlap to 1/t. -/
theorem rankedNear_overlap_nat (N : ℕ) {r t : ℝ} (ht : 1 ≤ t) :
    ((Finset.range N).filter (fun k => (2:ℝ)^k/(16*t) ≤ r ∧ r < 16*(2:ℝ)^k)).card ≤ 256*t := by
  classical
  let S := (Finset.range N).filter (fun k => (2:ℝ)^k/(16*t) ≤ r ∧ r < 16*(2:ℝ)^k)
  change (S.card:ℝ) ≤ 256*t
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    let b := S.max' hS
    have ha := S.min'_mem hS
    have hb := S.max'_mem hS
    have hab : a ≤ b := S.min'_le b hb
    have H : S ⊆ Finset.Icc a b := fun x hx => Finset.mem_Icc.mpr ⟨S.min'_le x hx,S.le_max' x hx⟩
    have hcard := Finset.card_le_card H
    rw [Nat.card_Icc] at hcard
    have ha' : r < 16*(2:ℝ)^a := (Finset.mem_filter.mp ha).2.2
    have hb' : (2:ℝ)^b/(16*t) ≤ r := (Finset.mem_filter.mp hb).2.1
    have hb'' := (div_le_iff₀ (by positivity : 0 < 16*t)).mp hb'
    have hab' : (2:ℝ)^b < (256*t)*(2:ℝ)^a := calc
      _ ≤ r*(16*t) := hb''
      _ < (16*(2:ℝ)^a)*(16*t) := mul_lt_mul_of_pos_right ha' (by positivity)
      _ = _ := by ring
    have hpow : (2:ℝ)^b=(2:ℝ)^a*(2:ℝ)^(b-a) := by rw [←pow_add,Nat.add_sub_of_le hab]
    rw [hpow,mul_comm (256*t)] at hab'
    have hlast := lt_of_mul_lt_mul_left hab' (by positivity : 0 ≤ (2:ℝ)^a)
    have hcast : (S.card:ℝ) ≤ ((b-a:ℕ):ℝ)+1 := by
      have hh : b+1-a = b-a+1 := by omega
      rw [hh] at hcard
      exact_mod_cast hcard
    exact hcast.trans ((weakDyadic_ge_rank (b-a)).trans hlast.le)
  · have HS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [HS]
    positivity

theorem rankedNear_overlap {m N : ℕ} (r : Fin m → ℝ) {t : ℝ} (ht : 1 ≤ t)
    (i : Fin m) :
    (∑ k : Fin N, if i ∈ rankedNearRows r t k.val then (1:ℝ) else 0) ≤ 256*t := by
  classical
  have H := rankedNear_overlap_nat N (r:=r i) ht
  simp only [rankedNearRows,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if (2:ℝ)^k/(16*t) ≤ r i ∧ r i < 16*(2:ℝ)^k then (1:ℝ) else 0),←Finset.sum_filter]
  simpa [Finset.sum_const,nsmul_eq_mul] using H

/-- A dimension-free numerical bound for the overlap factor. -/
theorem rankedNear_overlap_factor {t : ℝ} (ht : 1 ≤ t) : (256*t)^(1/t) ≤ 256*Real.exp 1 := by
  have ht0 : 0 < t := by linarith
  rw [Real.mul_rpow (by norm_num) ht0.le]
  have h1 : (256:ℝ)^(1/t) ≤ 256 := by
    calc
      _ ≤ (256:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_iff₀ ht0).mpr (by simpa using ht))
      _ = _ := Real.rpow_one _
  have h2 : t^(1/t) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos ht0]
    apply Real.exp_le_exp.mpr
    rw [mul_one_div]
    exact (div_le_iff₀ ht0).mpr (by linarith [Real.log_le_sub_one_of_pos ht0])
  exact mul_le_mul h1 h2 (by positivity) (by norm_num)

theorem rankedNear_weight_le_one {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (hμ : ∀ i, 0 < μ i) (hMass : ∑ i, μ i ≤ 1) (i : ι) : μ i ≤ 1 :=
  (Finset.single_le_sum (fun j _=> (hμ j).le) (Finset.mem_univ i)).trans hMass

/-- Finite dyadic levels for all columns, with a common upper index. -/
theorem rankedNear_level_exists {n : ℕ} (ν : Fin n → ℝ)
    (hν : ∀ j, 0 < ν j) (hMass : ∑ j, ν j ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ∃ level : Fin n → Fin N,
      ∀ j, (2:ℝ)^(level j).val ≤ weakLogWeight (ν j) ∧
        weakLogWeight (ν j) < 2*(2:ℝ)^(level j).val := by
  choose k hk using fun j => (weakDyadic_level (weakLogWeight_ge_one (hν j)
    (rankedNear_weight_le_one ν hν hMass j))).exists
  let N := Finset.univ.sup k+1
  have hN : 0 < N := by dsimp [N]; omega
  refine ⟨N,hN,fun j => ⟨k j,?_⟩,hk⟩
  have H : k j ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ j)
  dsimp [N]
  omega

/-- Each near block has a uniform mean bound, including empty rectangles. -/
theorem rankedNear_block_mean {m n N : ℕ}
    (A : Fin m → Fin n → ℝ) (μ : Fin m → ℝ) (ν : Fin n → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j)
    (hμmass : ∑ i, μ i ≤ 1) (hνmass : ∑ j, ν j ≤ 1)
    (level : Fin n → Fin N)
    (hlevel : ∀ j, (2:ℝ)^(level j).val ≤ weakLogWeight (ν j) ∧
        weakLogWeight (ν j) < 2*(2:ℝ)^(level j).val)
    {p q K : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) (hK : 0 < K)
    (hD1 : gridSquareFunctionSup p q A ≤ 1)
    (hD2 : gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i=>A i j) ≤ 1)
    (hweak : ∀ j, ((∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q))))^2*weakLogWeight (ν j) ≤ K^2)
    (k : Fin N) :
    (∫ z, matrixOperator p q (gaussianMatrix
      (fun i j => if level j=k then rankedBlock_nearPart A (fun i=>weakLogWeight (μ i))
        (fun j=>(level j).val) (p/(p-1)) i j else 0) z) ∂stdGaussianE (m*n)) ≤
      gaussianUniformConstant*(p/(p-1))^(1/2+1/q)/(1-q/2)*(2+K*Real.sqrt 20) := by
  classical
  let t := p/(p-1)
  let L := (2:ℝ)^k.val
  let r := fun i => weakLogWeight (μ i)
  let I := rankedNearRows r t k.val
  let J := rankedNearColumns level k
  let C := fun i j => if level j=k then rankedBlock_nearPart A r (fun j=>(level j).val) t i j else 0
  change (∫ z, matrixOperator p q (gaussianMatrix C z) ∂stdGaussianE (m*n)) ≤ _
  have hq : 1 < q := hp.trans_le hpq
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have hi (i : Fin m) (j : Fin n) (hi : i ∉ I) : C i j = 0 := by
    by_cases hj : level j=k
    · have hn : ¬ ((2:ℝ)^k.val/(16*t) ≤ r i ∧ r i < 16*(2:ℝ)^k.val) := by simpa [I,rankedNearRows] using hi
      simp [C,rankedBlock_nearPart,hj,hn]
    · simp [C,hj]
  have hj : ∀ i j, j ∉ J → C i j = 0 := by
    intro i j hj
    have hh : level j ≠ k := by simpa [J,rankedNearColumns] using hj
    simp [C,hh]
  have hAC : ∀ i j, |C i j| ≤ |A i j| := by
    intro i j
    unfold C rankedBlock_nearPart
    split <;> simp [abs_nonneg]
    split <;> simp [abs_nonneg]
  by_cases hI : I.Nonempty
  · by_cases hJ : J.Nonempty
    · apply rankedNear_weighted_uniform A C I J hI hJ μ ν hμ hν hμmass hνmass hi hj hAC
        hp hpq hq2 hK (show 1 ≤ L by exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
        hD1 hD2 hweak
      · intro i hi
        exact (Finset.mem_filter.mp hi).2.2
      · intro j hj
        have h : level j=k := (Finset.mem_filter.mp hj).2
        simpa [L,h] using hlevel j
    · have hz : C = 0 := by
        funext i j
        exact hj i j (by simp [Finset.not_nonempty_iff_eq_empty.mp hJ])
      rw [hz]
      have hzero (z : GSpace (m*n)) : gaussianMatrix (0 : Fin m → Fin n → ℝ) z = 0 := by funext i j; simp [gaussianMatrix]
      simp_rw [hzero]
      rw [matrixOperator_zero (by linarith : 0 < p) hqv]
      rw [integral_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg gaussianUniformConstant_nonneg (by positivity)) (by linarith)) (by positivity)
  · have hz : C = 0 := by
      funext i j
      exact hi i j (by simp [Finset.not_nonempty_iff_eq_empty.mp hI])
    rw [hz]
    have hzero (z : GSpace (m*n)) : gaussianMatrix (0 : Fin m → Fin n → ℝ) z = 0 := by funext i j; simp [gaussianMatrix]
    simp_rw [hzero]
    rw [matrixOperator_zero (by linarith : 0 < p) hqv]
    rw [integral_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg gaussianUniformConstant_nonneg (by positivity)) (by linarith)) (by positivity)

/-- Complete near-part estimate of Theorem B, using the concrete logarithmic
weights and any finite level assignment. No auxiliary local bound remains. -/
theorem rankedNear_weighted_bound {m n N : ℕ} [Nonempty (Fin N)] (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) (μ : Fin m → ℝ) (ν : Fin n → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j)
    (hμmass : ∑ i, μ i ≤ 1) (hνmass : ∑ j, ν j ≤ 1)
    (level : Fin n → Fin N)
    (hlevel : ∀ j, (2:ℝ)^(level j).val ≤ weakLogWeight (ν j) ∧
        weakLogWeight (ν j) < 2*(2:ℝ)^(level j).val)
    {p q K : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) (hK : 0 < K)
    (hD1 : gridSquareFunctionSup p q A ≤ 1)
    (hD2 : gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i=>A i j) ≤ 1)
    (hweak : ∀ j, ((∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q))))^2*weakLogWeight (ν j) ≤ K^2) :
    let C := rankedBlock_nearPart A (fun i=>weakLogWeight (μ i)) (fun j=>(level j).val) (p/(p-1))
    Integrable (fun z => matrixOperator p q (gaussianMatrix C z)) (stdGaussianE (m*n)) ∧
    (∫ z, matrixOperator p q (gaussianMatrix C z) ∂stdGaussianE (m*n)) ≤
      256*Real.exp 1*(gaussianUniformConstant*(p/(p-1))^(1/2+1/q)/(1-q/2)*(2+K*Real.sqrt 20)+3*K) := by
  intro C
  classical
  let t := p/(p-1)
  let v := q/(q-1)
  let r := fun i => weakLogWeight (μ i)
  let I := fun k : Fin N => rankedNearRows r t k.val
  let γ := gaussianUniformConstant*t^(1/2+1/q)/(1-q/2)*(2+K*Real.sqrt 20)
  let σ : Fin N → ℝ≥0 := fun k => ⟨K/Real.sqrt ((2:ℝ)^k.val),by positivity⟩
  have hq : 1 < q := hp.trans_le hpq
  have hpt : p.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqv : q.HolderConjugate v := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  obtain ⟨hvt,_,_,_,ht⟩ := mass_conjugate_parameters hpt hqv hpq hq2
  have ht1 : 1 ≤ t := by linarith
  have hγ : 0 ≤ γ := by
    dsimp [γ]
    exact mul_nonneg (div_nonneg (mul_nonneg gaussianUniformConstant_nonneg (by positivity)) (by linarith)) (by positivity)
  have hsupp (i : Fin m) (j : Fin n) (hi : i ∉ I (level j)) : C i j = 0 := by
    have h : ¬ ((2:ℝ)^(level j).val/(16*t) ≤ r i ∧ r i < 16*(2:ℝ)^(level j).val) :=
      by simpa [I,rankedNearRows] using hi
    change rankedBlock_nearPart A r (fun j=>(level j).val) t i j = 0
    simp [rankedBlock_nearPart,h]
  obtain ⟨hi,he⟩ := rankedBlock_near_integral hd C level I hsupp hpt hqv hvt
    (H := 256*t) (K := K) (γ := γ) (by positivity) hK
    (rankedNear_overlap r ht1) σ
    (fun k => by change 0 < K/Real.sqrt ((2:ℝ)^k.val); positivity)
    (fun k => rankedNear_dyadic_lipschitz A level (fun j=>weakLogWeight (ν j)) r hp hpq hq2 hK
      (fun j=>(hlevel j).1) hweak k)
    (fun k => by
      change (K/Real.sqrt ((2:ℝ)^k.val))^2 ≤ _
      rw [div_pow,Real.sq_sqrt (by positivity)])
    (fun k => rankedNear_block_mean A μ ν hμ hν hμmass hνmass level hlevel hp hpq hq2 hK hD1 hD2 hweak k)
  exact ⟨hi,he.trans (mul_le_mul_of_nonneg_right (rankedNear_overlap_factor ht1) (by positivity))⟩

#print axioms rankedNear_overlap_nat
#print axioms rankedNear_overlap
#print axioms rankedNear_overlap_factor
#print axioms rankedNear_weight_le_one
#print axioms rankedNear_level_exists
#print axioms rankedNear_block_mean
#print axioms rankedNear_weighted_bound
end
end APSS
