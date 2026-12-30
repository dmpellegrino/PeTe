import WeightedContraction
noncomputable section
namespace Helson
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem FirmSym.sandwich {A D : H →L[ℝ] H} (ha : FirmSym A)
    (hd : ∀ x, 0 ≤ ⟪x,D x⟫) (hc : Commute A D) (x : H) :
    0 ≤ ⟪x,(A*D) x⟫ ∧ ⟪x,(A*D) x⟫ ≤ ⟪x,D x⟫ := by
  have h := ha.compl.weighted hd ((Commute.one_left D).sub_left hc) x
  change ⟪x-A x,D x⟫ ≤ _ at h
  rw [inner_sub_left] at h
  change 0 ≤ ⟪x,A (D x)⟫ ∧ ⟪x,A (D x)⟫ ≤ _
  rw [← ha.sym x (D x)]
  exact ⟨by linarith,ha.toShortSym.weighted hd hc x⟩

variable {ι : Type*}

def chain (P : ι → H →L[ℝ] H) (l : List ι) : H →L[ℝ] H := (l.map P).prod

theorem chain_comm {P : ι → H →L[ℝ] H} {A : H →L[ℝ] H}
    (l : List ι) (hc : ∀ i ∈ l, Commute A (P i)) : Commute A (chain P l) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i l ih =>
    exact (hc i (by simp)).mul_right (ih fun j hj => hc j (by simp [hj]))

theorem chain_loss (P B : ι → H →L[ℝ] H)
    (hp : ∀ i, FirmSym (P i)) (hb : ∀ i, FirmSym (B i))
    (hd : ∀ i x, 0 ≤ ⟪x,(B i-P i) x⟫)
    (hpp : ∀ i j, i ≠ j → Commute (P i) (P j))
    (hbb : ∀ i j, i ≠ j → Commute (B i) (B j))
    (hbp : ∀ i j, i ≠ j → Commute (B i) (P j))
    (l : List ι) (hl : l.Nodup) :
    FirmSym (chain P l) ∧ ∀ x, 0 ≤ ⟪x,(chain B l-chain P l) x⟫ ∧
      ⟪x,(chain B l-chain P l) x⟫ ≤ (l.map fun i => ⟪x,(B i-P i) x⟫).sum := by
  induction l with
  | nil =>
    have h : FirmSym (1 : H →L[ℝ] H) :=
      ⟨⟨fun _ _ => rfl,fun _ => le_rfl⟩,fun x => (real_inner_self_eq_norm_sq x).symm.le⟩
    exact ⟨h,fun x => by simp [chain]⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hf,ht⟩ := ih hl
    have ne (j) (hj : j ∈ l) : i ≠ j := by rintro rfl; exact hi hj
    have pp := chain_comm (P := P) (A := P i) l fun j hj => hpp i j (ne j hj)
    have bb := chain_comm (P := B) (A := B i) l fun j hj => hbb i j (ne j hj)
    have bp := chain_comm (P := P) (A := B i) l fun j hj => hbp i j (ne j hj)
    refine ⟨(hp i).mul hf pp,?_⟩
    intro x
    have h1 := (hb i).sandwich (fun y => (ht y).1) (bb.sub_right bp) x
    have h2 := hf.sandwich (hd i) (bp.sub_left pp).symm x
    have he : chain B (i::l) - chain P (i::l) =
        B i * (chain B l - chain P l) + chain P l * (B i-P i) := by
      change B i * chain B l - P i * chain P l = _
      rw [← (bp.sub_left pp).eq,mul_sub,sub_mul]
      abel
    rw [he,ContinuousLinearMap.add_apply,inner_add_right,List.map_cons,List.sum_cons]
    exact ⟨add_nonneg h1.1 h2.1,by linarith [h1.2,h2.2,(ht x).2]⟩

structure OrderedStep (P B : H →L[ℝ] H) : Prop where
  small : FirmSym P
  large : FirmSym B
  gap : ∀ x, 0 ≤ ⟪x,(B-P) x⟫

theorem joint_loss (P B : ι → H →L[ℝ] H)
    (ho : ∀ i, OrderedStep (P i) (B i))
    (hpp : ∀ i j, i ≠ j → Commute (P i) (P j))
    (hbb : ∀ i j, i ≠ j → Commute (B i) (B j))
    (hbp : ∀ i j, i ≠ j → Commute (B i) (P j))
    (l : List ι) (hl : l.Nodup) (x : H) :
    ‖x-chain P l x‖^2 ≤ ⟪x,x-chain B l x⟫ +
      (l.map fun i => ⟪x,(B i-P i) x⟫).sum := by
  obtain ⟨hf,ht⟩ := chain_loss P B (fun i => (ho i).small) (fun i => (ho i).large)
    (fun i => (ho i).gap) hpp hbb hbp l hl
  have h := (ht x).2
  rw [ContinuousLinearMap.sub_apply,inner_sub_right] at h
  rw [norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq]
  linarith [hf.firm x]

#print axioms joint_loss
end Helson
