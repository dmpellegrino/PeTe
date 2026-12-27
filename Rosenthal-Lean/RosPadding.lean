import RosAssembly
import Mathlib.Logic.Equiv.Fin.Basic
open Finset
namespace RosPadding
variable {n N m b d L : ℕ}

def pad (n N : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun x i := if h : i.val < n then x ⟨i.val,h⟩ else 0
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp

theorem sum_pad (hn : n ≤ N) (x : Fin n → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (pad n N x i) = ∑ i, f (x i) := by
  symm
  apply Fintype.sum_of_injective (Fin.castLEEmb hn) (Fin.castLEEmb hn).injective
  · intro i hi
    have h : ¬ i.val < n := fun hlt => hi ⟨⟨i.val, hlt⟩, rfl⟩
    change f (if h : i.val < n then x ⟨i.val,h⟩ else 0) = 0
    rw [dif_neg h, hf]
  · intro i
    change f (x i) = f (if h : i.val < n then x ⟨i.val,h⟩ else 0)
    rw [dif_pos i.isLt]

def relabel {I J : Type} (e : J ≃ I) : (I → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun x j := x (e j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def outEquiv (d m L : ℕ) : (Fin d × Fin m) × Fin L ≃ Fin (d*m*L) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin L))).trans finProdFinEquiv

theorem real_blocks {p C : ℝ} (hp : 2 < p) (hm : 0 < m) (hb : 0 < b)
    (hn : n ≤ m*b) (hc : 0 ≤ C)
    (J : (Fin b → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (hJ : ∀ v, (∑ k, v k ^ 2)^(p/2) ≤ ∑ i, |J v i|^p ∧
      (∑ i, |J v i|^p) ≤ C * (∑ k, v k ^ 2)^(p/2)) :
    let d := ⌈(b:ℝ)^(p/2-1)⌉₊
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin (d*m*L) → ℝ),
    ∀ x, let U := (∑ i, |x i|^p) + (m:ℝ)^(1-p/2)*(∑ i, x i ^ 2)^(p/2)
         let V := (1/(d:ℝ)) * (∑ u, |T x u|^p)
         (1/2:ℝ) * U ≤ V ∧ V ≤ C * RosPartition.upperConstant (p/2) * U := by
  let d := ⌈(b:ℝ)^(p/2-1)⌉₊
  let P := (relabel (@finProdFinEquiv m b)).comp (pad n (m*b))
  let e := outEquiv d m L
  obtain ⟨T, hT⟩ := RosAssembly.real_blocks hp hm hb hc J hJ
  refine ⟨(relabel e.symm).comp (T.comp P), ?_⟩
  intro x
  have he (f : ℝ → ℝ) (hf : f 0 = 0) :
      ∑ i, f (P x i) = ∑ i, f (x i) :=
    (finProdFinEquiv.sum_comp (fun i => f (pad n (m*b) x i))).trans (sum_pad hn x f hf)
  have hg : ∑ i, |((relabel e.symm).comp (T.comp P)) x i|^p =
      ∑ i, |T (P x) i|^p := e.symm.sum_comp (fun i => |T (P x) i|^p)
  have h := hT (P x)
  dsimp only at h ⊢
  rw [hg]
  rw [he (fun a => |a|^p) (by simp [Real.zero_rpow (show p ≠ 0 by linarith)]),
    he (fun a => a^2) (by norm_num)] at h
  exact h

#print axioms real_blocks
end RosPadding
