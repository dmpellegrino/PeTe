import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic
open scoped BigOperators InnerProductSpace
open Module
noncomputable section
namespace QuditGram
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
set_option maxHeartbeats 600000
variable {n : ℕ}
theorem gram_basis (T : E →ₗ[ℝ] F) (dim : finrank ℝ E = n) :
    ∃ b : OrthonormalBasis (Fin n) ℝ E, ∀ i j, i ≠ j → ⟪T (b i), T (b j)⟫_ℝ = 0 := by
  have hs : ((LinearMap.adjoint T).comp T).IsSymmetric := by
    intro x y
    simp only [LinearMap.comp_apply,LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right]
  refine ⟨hs.eigenvectorBasis dim, ?_⟩
  intro i j h
  rw [← LinearMap.adjoint_inner_right,← LinearMap.comp_apply,hs.apply_eigenvectorBasis dim,
    real_inner_smul_right,(hs.eigenvectorBasis dim).orthonormal.2 h,mul_zero]

theorem energy (T : E →ₗ[ℝ] F) (b c : OrthonormalBasis (Fin n) ℝ E) :
    ∑ i, ‖T (b i)‖^2 = ∑ i, ‖T (c i)‖^2 := by
  let f := stdOrthonormalBasis ℝ F
  have aux (a : OrthonormalBasis (Fin n) ℝ E) :
      ∑ i, ‖T (a i)‖^2 = ∑ j, ‖LinearMap.adjoint T (f j)‖^2 := by
    simp_rw [← f.sum_sq_norm_inner (T _),← a.sum_sq_norm_inner (LinearMap.adjoint T _)]
    rw [Finset.sum_comm]
    simp_rw [LinearMap.adjoint_inner_right,real_inner_comm (T _)]
  exact (aux b).trans (aux c).symm

theorem many (f : Fin n → ℝ) (D : ℝ) (hb : ∀ i, 0 ≤ f i ∧ f i ≤ D)
    (he : (n:ℝ) ≤ ∑ i, f i ^ 2) :
    (n:ℝ) ≤ 2 * D^2 * (Finset.univ.filter (fun i => 1/2 ≤ f i)).card := by
  classical
  have h : ∑ i, f i ^ 2 ≤ ∑ i, ((1:ℝ)/2 + if 1/2 ≤ f i then D^2 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hp,hu⟩ := hb i
    split
    · nlinarith
    · nlinarith
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h
  nlinarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem normalize {m : ℕ} (T : E →ₗ[ℝ] F) (v : Fin m → E)
    (hv : Orthonormal ℝ v) (ho : ∀ i j, i ≠ j → ⟪T (v i),T (v j)⟫_ℝ = 0)
    (hl : ∀ i, 1/2 ≤ ‖T (v i)‖) (p : F → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hp : ∀ x, p (T x) ≤ D * ‖x‖) :
    ∃ H : Fin m → F, Orthonormal ℝ H ∧ (∀ i, H i ∈ LinearMap.range T) ∧
      ∀ t : Fin m → ℝ, p (∑ i, t i • H i) ≤ 2*D*Real.sqrt (∑ i, t i^2) := by
  let r := fun i => ‖T (v i)‖⁻¹
  have hpos (i) : 0 < ‖T (v i)‖ := by linarith [hl i]
  refine ⟨fun i => r i • T (v i), ?_, fun i => ⟨r i • v i,map_smul T _ _⟩,?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    rw [real_inner_smul_left,real_inner_smul_right]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,real_inner_self_eq_norm_sq]
      unfold r
      rw [sq,← mul_assoc _ ‖T (v i)‖ ‖T (v i)‖,inv_mul_cancel₀ (hpos i).ne',one_mul,inv_mul_cancel₀ (hpos i).ne']
    · rw [if_neg h,ho i j h,mul_zero,mul_zero]
  intro t
  let u := fun i => t i * r i
  have hu : ‖∑ i, u i • v i‖ ≤ 2 * Real.sqrt (∑ i, t i^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← real_inner_self_eq_norm_sq,hv.inner_sum,mul_pow,Real.sq_sqrt (by positivity),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hr : r i ≤ 2 := (inv_le_iff_one_le_mul₀ (hpos i)).mpr (by linarith [hl i])
    have hr0 : 0 ≤ r i := (inv_pos.mpr (hpos i)).le
    simp only [RCLike.conj_to_real,← sq,u,mul_pow]
    rw [mul_comm (t i ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hr 2) (sq_nonneg _)
  have ht := (hp _).trans (mul_le_mul_of_nonneg_left hu hd)
  rw [map_sum,← mul_assoc,mul_comm D] at ht
  simpa only [map_smul,u,smul_smul] using ht

theorem extract (T : E →ₗ[ℝ] F) (dim : finrank ℝ E = n)
    (b : OrthonormalBasis (Fin n) ℝ E) (he : (n:ℝ) ≤ ∑ i, ‖T (b i)‖^2)
    (p : F → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ x, ‖T x‖ ≤ D * ‖x‖) (hp : ∀ x, p (T x) ≤ D * ‖x‖) :
    ∃ m : ℕ, (n:ℝ) ≤ 2 * D^2 * m ∧ ∃ H : Fin m → F,
      Orthonormal ℝ H ∧ (∀ i, H i ∈ LinearMap.range T) ∧
      ∀ t : Fin m → ℝ, p (∑ i, t i • H i) ≤ 2*D*Real.sqrt (∑ i, t i^2) := by
  classical
  obtain ⟨c,hc⟩ := gram_basis T dim
  rw [energy T b c] at he
  let S := Finset.univ.filter (fun i => 1/2 ≤ ‖T (c i)‖)
  have h := many (fun i => ‖T (c i)‖) D (fun i => ⟨norm_nonneg _,
    by simpa only [c.orthonormal.norm_eq_one,mul_one] using hb (c i)⟩) he
  let e := S.equivFin.symm
  let j := fun i => (e i).val
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  refine ⟨S.card,h,normalize T (c ∘ j) (c.orthonormal.comp j hj) ?_ ?_ p hd hp⟩
  · exact fun i k hne => hc _ _ (hj.ne hne)
  · exact fun i => (Finset.mem_filter.mp (e i).property).2

#print axioms extract

theorem dyadic_extract (T : E →ₗ[ℝ] F) (dim : finrank ℝ E = n) (hn : 0 < n)
    (b : OrthonormalBasis (Fin n) ℝ E) (he : (n:ℝ) ≤ ∑ i, ‖T (b i)‖^2)
    (p : F → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ x, ‖T x‖ ≤ D * ‖x‖) (hp : ∀ x, p (T x) ≤ D * ‖x‖) :
    ∃ q : ℕ, (∃ m : ℕ, q = 2^m) ∧ q ≤ n ∧ (n:ℝ) ≤ 4 * D^2 * q ∧
      ∃ H : Fin q → F, Orthonormal ℝ H ∧ (∀ i, H i ∈ LinearMap.range T) ∧
      ∀ t : Fin q → ℝ, p (∑ i, t i • H i) ≤ 2*D*Real.sqrt (∑ i, t i^2) := by
  classical
  obtain ⟨c,hc⟩ := gram_basis T dim
  rw [energy T b c] at he
  let S := Finset.univ.filter (fun i => 1/2 ≤ ‖T (c i)‖)
  have h : (n:ℝ) ≤ 2 * D^2 * S.card := many (fun i => ‖T (c i)‖) D (fun i =>
    ⟨norm_nonneg _,by simpa only [c.orthonormal.norm_eq_one,mul_one] using hb (c i)⟩) he
  have hne : S.card ≠ 0 := by
    intro hz
    rw [hz,Nat.cast_zero,mul_zero] at h
    exact (not_le_of_gt (by exact_mod_cast hn : (0:ℝ) < n)) h
  let q := 2 ^ Nat.log 2 S.card
  have hq : q ≤ S.card := Nat.pow_log_le_self 2 hne
  have hu : S.card ≤ q*2 := by
    simpa only [pow_succ] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) S.card).le
  have hr : (n:ℝ) ≤ 4 * D^2 * q := by
    have hh : (S.card:ℝ) ≤ (q:ℝ)*2 := by exact_mod_cast hu
    exact h.trans ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*D^2)).trans_eq (by ring))
  let e := (Fin.castLEEmb hq).trans S.equivFin.symm.toEmbedding
  let j := fun i => (e i).val
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  refine ⟨q,⟨_,rfl⟩,hq.trans (by simpa using S.card_le_univ),hr,
    normalize T (c ∘ j) (c.orthonormal.comp j hj) ?_ ?_ p hd hp⟩
  · exact fun i k hne' => hc _ _ (hj.ne hne')
  · exact fun i => (Finset.mem_filter.mp (e i).property).2

#print axioms dyadic_extract
end QuditGram
