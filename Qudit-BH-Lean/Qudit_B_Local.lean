import Qudit_B_Dilation
import Qudit_B_Gram
open QuditDilation QuditUniform QuditGram
namespace QuditLocal
noncomputable section
variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Idx n) (Idx n) ℝ
abbrev HS (n : ℕ) := EuclideanSpace ℝ (Idx n × Idx n)
abbrev dim (n : ℕ) := Fintype.card (Idx n)
set_option maxHeartbeats 600000

def pack : Mat n →ₗ[ℝ] HS n where
  toFun A := fun p => A p.1 p.2 / Real.sqrt (dim n)
  map_add' A B := by ext p; simp [add_div]
  map_smul' r A := by ext p; simp [mul_div_assoc]

def unpack : HS n →ₗ[ℝ] Mat n where
  toFun v := Matrix.of fun i j => v (i,j) * Real.sqrt (dim n)
  map_add' x y := by ext i j; simp [add_mul]
  map_smul' r x := by ext i j; simp [mul_assoc]

theorem inv (hn : 0 < n) (A : Mat n) : unpack (pack A) = A := by
  have hp : 0 < dim n := by simp [dim,Idx,hn]
  ext i j
  exact div_mul_cancel₀ _ (by positivity : Real.sqrt (dim n) ≠ 0)

theorem pack_sq (A : Mat n) : ‖pack A‖^2 =
    (∑ i, ∑ j, (A i j)^2) / dim n := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity),Fintype.sum_prod_type]
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,Real.norm_eq_abs,sq_abs,
    div_pow,Real.sq_sqrt (by positivity : 0 ≤ (dim n : ℝ)),Finset.sum_div]

def act : Mat n →ₗ[ℝ] (Big n →L[ℝ] Big n) where
  toFun A := (Matrix.toEuclideanLin A).toContinuousLinearMap
  map_add' A B := by ext x i; simp
  map_smul' r A := by ext x i; simp

theorem column (A : Mat n) (j : Idx n) (i : Idx n) :
    act A ((EuclideanSpace.basisFun (Idx n) ℝ) j) i = A i j := by
  change (∑ k, A i k * (EuclideanSpace.basisFun (Idx n) ℝ j) k) = _
  simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]

theorem dominated (hn : 0 < n) (A : Mat n) : ‖pack A‖ ≤ ‖act A‖ := by
  have hp : 0 < dim n := by simp [dim,Idx,hn]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [pack_sq, div_le_iff₀ (by positivity : (0:ℝ) < dim n),Finset.sum_comm]
  have hu (j : Idx n) : ∑ i, A i j ^ 2 ≤ ‖act A‖^2 := by
    let b := EuclideanSpace.basisFun (Idx n) ℝ
    have h := (act A).le_opNorm (b j)
    rw [b.orthonormal.norm_eq_one,mul_one] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)] at h2
    simpa only [b,column,Real.norm_eq_abs,sq_abs] using h2
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu j)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,dim,mul_comm] using hs

def family (s : Signs n) : Vec n →ₗ[ℝ] Mat n where
  toFun x := ∑ i, x i • M s i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum,smul_smul]

theorem family_basis (s : Signs n) (i : Fin n) :
    family s (EuclideanSpace.basisFun (Fin n) ℝ i) = M s i := by
  simp [family,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,ite_smul]

theorem energy_sum (hn : 0 < n) (s : Signs n) :
    ∑ i, ‖(pack.comp (family s)) (EuclideanSpace.basisFun (Fin n) ℝ i)‖^2 = (n:ℝ) := by
  have hp : 0 < dim n := by simp [dim,Idx,hn]
  simp only [LinearMap.comp_apply,family_basis,pack_sq,energy hn]
  have hnz : (dim n : ℝ) ≠ 0 := by positivity
  simp [dim] at hnz
  simp [dim,hnz]

theorem family_props (s : Signs n) (x : Vec n) :
    (family s x).transpose = family s x ∧ (family s x).trace = 0 := by
  simp [family,Matrix.transpose_sum,QuditDilation.symm,Matrix.trace_sum,trace_zero]

theorem real_family (hn : 0 < n) :
    ∃ q : ℕ, (∃ m : ℕ, q = 2^m) ∧ q ≤ n ∧ n ≤ 4096*q ∧
    ∃ H : Fin q → Mat n, Orthonormal ℝ (fun i => pack (H i)) ∧
      (∀ i, (H i).transpose = H i ∧ (H i).trace = 0) ∧
      ∀ t : Fin q → ℝ, ‖∑ i, t i • act (H i)‖ ≤ 64 * Real.sqrt (∑ i, t i^2) := by
  obtain ⟨s,hs⟩ := exists_op hn
  let T := pack.comp (family s)
  have ha (x : Vec n) : ‖act (family s x)‖ ≤ 32 * ‖x‖ := by
    change ‖act (∑ i, x i • M s i)‖ ≤ _
    rw [map_sum]
    simp_rw [map_smul]
    exact hs x
  have he (x : Vec n) : unpack (T x) = family s x := inv hn _
  obtain ⟨q,hq,hu,hc,B,hB,hr,hp⟩ :=
    dyadic_extract T (by simp [Vec]) hn (EuclideanSpace.basisFun (Fin n) ℝ)
      (energy_sum hn s).ge (fun v => ‖act (unpack v)‖) (by norm_num : (0:ℝ) ≤ 32)
      (fun x => (dominated hn _).trans (ha x)) (fun x => by dsimp only; rw [he]; exact ha x)
  have hcard : n ≤ 4096*q := by
    norm_num at hc
    exact_mod_cast hc
  refine ⟨q,hq,hu,hcard,fun i => unpack (B i),?_,?_,?_⟩
  · have eq (i) : pack (unpack (B i)) = B i := by
      obtain ⟨x,hx⟩ := hr i
      rw [← hx,he]
      rfl
    simp_rw [eq]
    exact hB
  · intro i
    obtain ⟨x,hx⟩ := hr i
    dsimp only
    rw [← hx,he]
    exact family_props s x
  · intro t
    have h := hp t
    simp only [map_sum,map_smul] at h
    norm_num at h
    exact h

#print axioms dominated
#print axioms energy_sum
#print axioms real_family
end
end QuditLocal
