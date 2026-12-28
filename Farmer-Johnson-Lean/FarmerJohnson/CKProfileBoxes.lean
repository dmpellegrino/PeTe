import FarmerJohnson.CKProfileUnion
namespace FarmerJohnson.CK
noncomputable section
variable {n : ℕ}

def boxProfiles (n k d : ℕ) : Finset (LiftProfile n) := by
  classical
  exact Finset.univ.filter fun p => ∀ i, k-d ≤ (p i).1.val ∧ (p i).1.val ≤ k ∧
      k ≤ (p i).2.val ∧ (p i).2.val ≤ k+d

theorem mem_boxProfiles (k d : ℕ) (p : LiftProfile n) :
    p ∈ boxProfiles n k d ↔ ∀ i, k-d ≤ (p i).1.val ∧ (p i).1.val ≤ k ∧
      k ≤ (p i).2.val ∧ (p i).2.val ≤ k+d := by
  classical
  simp [boxProfiles]

theorem boxProfiles_card (n k d : ℕ) : (boxProfiles n k d).card ≤ (d+1)^8 := by
  classical
  let F (p : ↥(boxProfiles n k d)) (i : Fin 4) : Fin (d+1) × Fin (d+1) :=
    have h := (mem_boxProfiles k d p.val).mp p.property i
    (⟨k-(p.val i).1.val,by omega⟩,⟨(p.val i).2.val-k,by omega⟩)
  have hi : Function.Injective F := by
    intro p q h
    apply Subtype.ext
    funext i
    have hp := (mem_boxProfiles k d p.val).mp p.property i
    have hq := (mem_boxProfiles k d q.val).mp q.property i
    have h1 := congrArg (fun z : Fin (d+1) × Fin (d+1) => z.1.val) (congrFun h i)
    have h2 := congrArg (fun z : Fin (d+1) × Fin (d+1) => z.2.val) (congrFun h i)
    dsimp [F] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have H := Fintype.card_le_of_injective F hi
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] at H
  convert H using 1
  ring

theorem profile_box_cover (D : ℕ) (hD : 4 ≤ D) (hn : 6 ≤ n) (p : LiftProfile n)
    (hp : ProfileCondition (1/(4*(D:ℝ))) p) :
    ∃ k ∈ Finset.Icc 1 (n-2), 5*k ≤ 3*n ∧ p ∈ boxProfiles n k (k/D) := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => (p i).1.val) Finset.univ_nonempty
  let k := (p j).1.val
  have ha (i) : (p i).1.val ≤ k := hj i (Finset.mem_univ _)
  have hb (i) : k ≤ (p i).2.val := hp.2.2.2 j i
  have hA : profileSizeA p ≤ 4*k := by
    simpa [profileSizeA] using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ha i))
  have hB : 4*k ≤ profileSizeB p := by
    simpa [profileSizeB] using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i))
  have hd : (0:ℝ)<4*D := by positivity
  have hs := hp.2.2.1
  rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul] at hs
  have hh := (lt_div_iff₀ hd).mp (sub_lt_iff_lt_add'.mpr hs)
  have hn' : profileSizeB p * (4*D) < profileSizeA p + profileSizeA p*(4*D) := by
    exact_mod_cast (show (profileSizeB p:ℝ)*(4*D) < profileSizeA p + (profileSizeA p:ℝ)*(4*D) by linarith)
  have hgap : (profileSizeB p-profileSizeA p)*D ≤ k := by
    rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
    nlinarith
  have hdiff := (Nat.le_div_iff_mul_le (by omega : 0<D)).mpr hgap
  have hsmall : 4*(k/D) ≤ k := by
    exact (Nat.mul_le_mul_right _ hD).trans (Nat.mul_div_le k D)
  have hpos := hp.1
  have hhalf := hp.2.1
  refine ⟨k,Finset.mem_Icc.mpr (by omega),by omega,(mem_boxProfiles _ _ _).mpr ?_⟩
  intro i
  have hi : (p i).2.val - (p i).1.val ≤ profileSizeB p - profileSizeA p := by
    have H := Finset.single_le_sum (f:=fun l => (p l).2.val - (p l).1.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [Finset.sum_tsub_distrib _ (fun l _ => (ha l).trans (hb l))] at H
    exact H
  have := ha i
  have := hb i
  omega
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.mem_boxProfiles
#print axioms FarmerJohnson.CK.boxProfiles_card
#print axioms FarmerJohnson.CK.profile_box_cover
