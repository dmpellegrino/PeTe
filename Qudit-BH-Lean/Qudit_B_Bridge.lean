import Qudit_B_Refine
import Qudit_B_Expansion
namespace QuditMainIntegration
open Classical QuditLemma61 QuditAmplification QuditStep QuditRefine QuditGlobalMatrixNorm
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
attribute [local instance 10000] decEqUniform
variable {K q h d : ℕ} {H : Fin q → Op (Fin K)} {s : Stage}
variable {V A : Type} [Fintype V]

theorem word_wt (w : V → Option A) : (wordSupport w).card = ∑ v, wt (w v) := by
  rw [wordSupport]
  trans ∑ _v ∈ Finset.univ.filter (fun v => (w v).isSome), (1:ℕ)
  · simp
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases w i <;> simp [wt]

def relabel {P : Type} (w : P ↪ (V → Option A)) (hw : ∀ p, ∑ v, wt (w p v) = d)
    {n N : ℕ} (a : Fin n ≃ V) (b : Fin N ≃ P) :
    Fin N ↪ DegreeWords (Fin n) A d where
  toFun i := ⟨fun j => w (b i) (a j),by
    rw [word_wt,← hw (b i)]
    exact Fintype.sum_equiv a _ _ (fun _ => rfl)⟩
  inj' := by
    intro i j he
    apply b.injective
    apply w.injective
    funext v
    obtain ⟨k,rfl⟩ := a.surjective v
    exact congrFun (congrArg Subtype.val he) k

theorem transfer {P R : Type} [Fintype P] (X : Option (Alphabet K) → Op (Fin K))
    (w : P ↪ (V → Option (Alphabet K))) (hw : ∀ p, ∑ v, wt (w p v) = d)
    (u : P → ℂ) (T : Op R) (c : R ≃ (V → Fin K))
    (he : ∀ x y, T (e y) x = ∑ p, u p * ∏ v, X (w p v) (e (c y v)) (c x v))
    {n N : ℕ} (a : Fin n ≃ V) (b : Fin N ≃ P) :
    ‖synth (fun _ => X) (relabel w hw a b) (u ∘ b)‖ = ‖T‖ := by
  let r : R ≃ (Fin n → Fin K) := c.trans (Equiv.arrowCongr a.symm (Equiv.refl _))
  rw [← unitaryConj_norm (liftEquiv r) T]
  congr 1
  apply clm_ext_e
  intro y
  ext x
  obtain ⟨j,rfl⟩ := r.surjective y
  obtain ⟨i,rfl⟩ := r.surjective x
  have hi : (liftEquiv r).symm (e (r j)) = e j := by
    rw [← liftEquiv_e,LinearIsometryEquiv.symm_apply_apply]
  rw [unitaryConj_apply,hi,QuditTensorTwo.liftEquiv_coord,r.symm_apply_apply,he]
  simp only [synth,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,lp.coeFn_sum,
    Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,tensorWord_coord]
  apply Fintype.sum_equiv b
  intro p
  apply congrArg (fun z => u (b p) * z)
  apply Fintype.prod_equiv a
  intro k
  rfl

def bridgeCoeff (w : Words H d s) (p : Items h w.word) : ℂ :=
  (((Real.sqrt (Fintype.card s.index))⁻¹ * w.coeff p.1.1 p.1.2 : ℝ) : ℂ) *
    (((Real.sqrt h)⁻¹ : ℝ) : ℂ)^d

theorem bridge_entry (w : Words H d s)
    (X : Option (Alphabet K) → Op (Fin K)) (hX : X none = 1)
    (g : Fin q × Fin h ↪ Alphabet K)
    (hex : ∀ a, H a = (Real.sqrt h)⁻¹ • ∑ b, X (some (g (a,b)))) (x y : s.space) :
    normalized s (e y) x = ∑ p : Items h w.word, bridgeCoeff w p *
      ∏ v, X (expand g w.word p v) (e (w.coord y v)) (w.coord x v) := by
  rw [normalized_entry w,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [expanded_product H X hX g _ hex _ (w.wt p)]
  simp only [Finset.mul_sum,bridgeCoeff,mul_assoc]
  rfl

theorem bridge_flat [Nonempty (Fin q)] (old : Built H d s) (hh : 0 < h)
    (w : Words H d s) (p : Items h w.word) :
    ‖bridgeCoeff w p‖^2 * Fintype.card (Items h w.word) = 1 := by
  rw [bridgeCoeff,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow, sq_abs,
    ← pow_mul,mul_comm d 2,pow_mul,sq_abs,inv_pow,Real.sq_sqrt (by positivity),
    item_card h w.word (d:=d) w.wt,Nat.cast_mul,Nat.cast_pow,mul_mul_mul_comm,
    normalized_sq old w p.1,one_mul,inv_pow,inv_mul_cancel₀ (by positivity)]

theorem bridge [Nonempty (Fin q)] (old : QuditStep.Built H d s) (hh : 0 < h)
    (X : Option (Alphabet K) → Op (Fin K)) (hX : X none = 1)
    (g : Fin q × Fin h ↪ Alphabet K)
    (hex : ∀ a, H a = (Real.sqrt h)⁻¹ • ∑ b, X (some (g (a,b)))) :
    ∃ (n N : ℕ) (f : Fin N ↪ DegreeWords (Fin n) (Alphabet K) d) (u : Fin N → ℂ),
      d ≤ n ∧ N = q^(d*(d+1)/2)*h^d ∧ (∀ i, ‖u i‖^2 * N = 1) ∧
        ‖synth (fun _ => X) f u‖ = ‖QuditStep.normalized s‖ := by
  obtain ⟨w⟩ := words_exist old
  let a := (Fintype.equivFin w.V).symm
  let b := (Fintype.equivFin (Items h w.word)).symm
  have hw := weight (d:=d) g w.word w.wt
  let f := relabel (expand g w.word) hw a b
  refine ⟨_,_,f,bridgeCoeff w ∘ b,?_,?_,fun i => bridge_flat old hh w (b i),?_⟩
  · have hc : 0 < Fintype.card (s.index × w.B) := by
      rw [total_count old w]
      exact pow_pos Fintype.card_pos _
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hc
    apply le_trans (w.wt i).symm.le
    calc
      _ ≤ ∑ _ : w.V, (1 : ℕ) := Finset.sum_le_sum (fun v _ => by split <;> simp)
      _ = _ := by simp
  · rw [item_card h w.word (d:=d) w.wt,total_count old w,Fintype.card_fin]
  · exact transfer X _ hw (bridgeCoeff w) _ w.coord (bridge_entry w X hX g hex) a b

#print axioms bridge
end
end QuditMainIntegration
