import Qudit_B_Uniform
open QuditSigns QuditUniform
namespace QuditDilation
noncomputable section
variable {n : ℕ}
abbrev Idx (n : ℕ) := Fin n ⊕ Fin n
abbrev Big (n : ℕ) := EuclideanSpace ℝ (Idx n)
def M (s : Signs n) (i : Fin n) : Matrix (Idx n) (Idx n) ℝ :=
  Matrix.of fun a b => match a,b with
    | .inl j,.inr k => sign (s (i,j,k)) / Real.sqrt n
    | .inr k,.inl j => sign (s (i,j,k)) / Real.sqrt n
    | _,_ => 0

theorem symm (s : Signs n) (i : Fin n) : (M s i).transpose = M s i := by
  ext a b
  cases a <;> cases b <;> rfl

theorem trace_zero (s : Signs n) (i : Fin n) : (M s i).trace = 0 := by
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro a _
  cases a <;> rfl

theorem energy (hn : 0 < n) (s : Signs n) (i : Fin n) :
    ∑ a, ∑ b, (M s i a b)^2 = (Fintype.card (Idx n) : ℝ) := by
  have h (j k : Fin n) : (sign (s (i,j,k)) / Real.sqrt n)^2 = 1/(n:ℝ) := by
    rw [div_pow,Real.sq_sqrt (by positivity)]
    unfold sign
    split <;> norm_num
  simp only [Fintype.sum_sum_type,M,Matrix.of_apply,h]
  simp [Idx,hn.ne']

def side (x : Big n) (f : Fin n → Idx n) : Vec n := fun i => x (f i)

theorem sides (x : Big n) (hx : ‖x‖ ≤ 1) :
    ‖side x Sum.inl‖ ≤ 1 ∧ ‖side x Sum.inr‖ ≤ 1 := by
  simp only [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs,Fintype.sum_sum_type,
    Real.sqrt_le_iff,one_pow,side] at hx ⊢
  constructor <;> refine ⟨by norm_num,?_⟩
  · exact le_trans (le_add_of_nonneg_right (by positivity)) hx.2
  · exact le_trans (le_add_of_nonneg_left (by positivity)) hx.2

def pair (s : Signs n) (x : Vec n) (y z : Big n) : ℝ :=
  ∑ i, ∑ a, ∑ b, M s i a b * (x i * y a * z b)

theorem split_pair (s : Signs n) (x : Vec n) (y z : Big n) :
    pair s x y z =
      (form s x (side y Sum.inl) (side z Sum.inr) +
       form s x (side z Sum.inl) (side y Sum.inr)) / Real.sqrt n := by
  unfold pair form
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_sum_type,M,Matrix.of_apply,zero_mul,Finset.sum_const_zero,
    zero_add,add_zero,add_div,Finset.sum_div,side]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem exists_real (hn : 0 < n) :
    ∃ s : Signs n, ∀ x : Vec n, ∀ y z : Big n, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
      |pair s x y z| ≤ 32 := by
  obtain ⟨s,hs⟩ := uniform hn
  refine ⟨s,?_⟩
  intro x y z hx hy hz
  obtain ⟨yl,yr⟩ := sides y hy
  obtain ⟨zl,zr⟩ := sides z hz
  have hp : 0 < Real.sqrt n := by positivity
  rw [split_pair,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (abs_add_le _ _).trans ((add_le_add (hs x _ _ hx yl zr)
    (hs x _ _ hx zl yr)).trans_eq (by ring))

#print axioms energy
#print axioms symm
#print axioms trace_zero
#print axioms exists_real

open scoped InnerProductSpace
def op (s : Signs n) (i : Fin n) : Big n →L[ℝ] Big n :=
  (Matrix.toEuclideanLin (M s i)).toContinuousLinearMap

theorem pairing (s : Signs n) (x : Vec n) (y z : Big n) :
    ⟪y, (∑ i, x i • op s i) z⟫_ℝ = pair s x y z := by
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,inner_sum,
    real_inner_smul_right,pair]
  apply Finset.sum_congr rfl
  intro i _
  change x i * (∑ a, (∑ b, M s i a b * z b) * star (y a)) = _
  simp only [star_trivial,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem scale_out {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ∀ c : ℝ, ∀ x, f (c • x) = c * f x)
    (C : ℝ) (h : ∀ x, ‖x‖ ≤ 1 → |f x| ≤ C) (x : E) : |f x| ≤ C * ‖x‖ := by
  by_cases hx : x = 0
  · have hz := hf 0 x
    simp at hz
    simp [hx,hz]
  have hp := norm_pos_iff.mpr hx
  have hu := h (‖x‖⁻¹ • x) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne'])
  rw [hf,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm ‖x‖] at hu
  exact hu

theorem exists_op (hn : 0 < n) :
    ∃ s : Signs n, ∀ x : Vec n, ‖∑ i, x i • op s i‖ ≤ 32 * ‖x‖ := by
  obtain ⟨s,hs⟩ := exists_real hn
  refine ⟨s,fun x => ?_⟩
  let T := ∑ i, x i • op s i
  have h1 (y z : Big n) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
      |⟪y,T z⟫_ℝ| ≤ 32 * ‖x‖ := by
    apply scale_out (fun u : Vec n => ⟪y,(∑ i, u i • op s i) z⟫_ℝ) _ 32 _ x
    · intro c u
      simp only [PiLp.smul_apply,smul_eq_mul,← smul_smul,← Finset.smul_sum,
        ContinuousLinearMap.smul_apply,real_inner_smul_right]
    · intro u hu
      simp only [pairing]
      exact hs u y z hu hy hz
  have h2 (y z : Big n) : |⟪y,T z⟫_ℝ| ≤ 32 * ‖x‖ * ‖z‖ * ‖y‖ := by
    apply scale_out (fun v => ⟪v,T z⟫_ℝ) (fun c v => real_inner_smul_left _ _ _) _ _ y
    intro v hv
    exact scale_out (fun w => ⟪v,T w⟫_ℝ) (by intro c w; simp only [map_smul,real_inner_smul_right])
      _ (fun w hw => h1 v w hv hw) z
  apply ContinuousLinearMap.opNorm_le_bound T (by positivity)
  intro z
  have h := h2 (T z) z
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at h
  rcases (norm_nonneg (T z)).eq_or_lt with he|he
  · rw [← he]; positivity
  exact le_of_mul_le_mul_right h he

#print axioms exists_op
end
end QuditDilation
