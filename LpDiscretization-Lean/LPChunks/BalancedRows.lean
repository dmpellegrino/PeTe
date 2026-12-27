import LPChunks.BalanceColumnAssembly
import LPChunks.CrossMatrixAssembly

namespace PTInterlace
open scoped RealInnerProductSpace

variable {M d J : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- All data used at the projection and interpolation steps come
from one minimizer, independently of the test vector. -/
theorem balanced_rows (a : Fin M → E) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hJ : 0 < J) (Q L : Fin (2*J) → ℝ) (R B ω : ℝ)
    (hω : 0 < ω) (hQ : ∀ m, 2 ≤ Q m)
    (hL : ∀ m, 2 ≤ L m) (hB : ∀ m, L m ≤ B) (hR : 0 < R) :
    ∃ (θ : Fin M → ℝ) (H : E →ₗ[ℝ] (Fin M → ℝ))
      (v : Fin M → Fin (2*J) → E) (lam : Fin M → Fin (2*J) → ℝ),
      (∀ j, 0 ≤ θ j ∧ θ j ≤ 1) ∧
      ((Finset.univ.filter (fun j => θ j < 1/2)).card : ℝ) ≤ ω*(M : ℝ)/4 ∧
      (∀ x i, H x i = θ i * ⟪a i,x⟫) ∧
      (∀ i m, ‖v i m‖ ≤ 1) ∧
      (∀ i m, 0 ≤ lam i m) ∧
      (∀ i m, lam i m ≤ 1/(4*(L m*R)^(Q m))) ∧
      (∀ i m, (∑ j, |H (v i m) j|^(Q m)) ≤ (L m*R)^(Q m)) ∧
      (∀ j m, (∑ i, lam i m*|H (v i m) j|^(Q m)) ≤ 8*(J : ℝ)/ω) ∧
      (∀ i m, innerₗ E (a i-v i m) = lam i m • momentGradient H (Q m) (v i m)) ∧
      ∀ i m, ‖a i-v i m‖ =
        ⨅ w : momentSublevel H (Q m) ((L m*R)^Q m), ‖a i-(w : E)‖ := by
  classical
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
  let b := fun i => e (a i)
  have hb (i : Fin M) : (∑ l, (b i l)^2) ≤ 1 := by
    have h : ‖a i‖^2 ≤ 1 := by nlinarith [ha i,norm_nonneg (a i)]
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply] at h
    change (∑ l, (a i l)^2) ≤ 1
    simpa [sq] using h
  obtain ⟨z,hz,lam,hmin,_,hdiscard,hslot,hcol⟩ :=
    balance_manuscript_normal_columns hJ b b Q L R B ω hω hQ hL hB hR hb
  let H := balanceLinearMap b z.1
  let v := fun i m => e.symm (z.2 (i,m))
  have he (i) : e.symm (b i) = a i := e.symm_apply_apply _
  refine ⟨z.1,H,v,fun i m => lam (i,m),hz.1,hdiscard,?_,
    fun i m => (hslot (i,m)).1,fun i m => (hslot (i,m)).2.1.1,
    fun i m => (hslot (i,m)).2.1.2,?_,hcol,?_,?_⟩
  · intro x i
    change z.1 i * (∑ l, a i l * x l) = _
    simp [PiLp.inner_apply,mul_comm]
  · intro i m
    have hv (l) : v i m l = z.2 (i,m) l := congrFun (e.apply_symm_apply _) l
    change (∑ j, |z.1 j * (∑ l, b j l * v i m l)|^Q m) ≤ _
    simpa only [hv,balanceMoment] using (hz.2 (i,m)).2
  · intro i m
    have h := (hslot (i,m)).2.2.1
    change innerₗ E (e.symm (b i)-v i m) = _ at h
    rw [he] at h
    exact h
  · intro i m
    have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
    have h := balance_slice_moment_projection b
      (fun s : Fin M × Fin (2*J) => b s.1) (fun s => Q s.2) (fun s => L s.2)
      R (1/(4*(J : ℝ))) (4/ω) (by positivity)
      (fun s => by linarith [hQ s.2]) (fun s => hL s.2) hR.le (fun s => hb s.1)
      z hz (hmin.on_subset Set.inter_subset_left) (i,m)
    rw [← he i]
    exact h.2.2

#print axioms balanced_rows
end PTInterlace

