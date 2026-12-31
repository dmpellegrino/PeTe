import RosWeightedCopyExposure
open Finset
namespace RosWeighted
noncomputable section
variable {I X Q : Type} [DecidableEq I] [DecidableEq X] [DecidableEq Q]

theorem copySwap_label (rank : I × X → ℕ) (hinj : Function.Injective rank)
    (n : ℕ) (i : I) (a : X) (hr : rank (i,a) = n)
    (x y z : CopySample I X Q)
    (hxy : copyLabel rank n x = copyLabel rank n y)
    (hz : copyLabel rank (n+1) z = copyLabel rank (n+1) x) :
    copyLabel rank (n+1)
      (copySwap i a (x.1 i a) (y.1 i a) (x.2 (i,a)) (y.2 (i,a)) z) =
      copyLabel rank (n+1) y := by
  rw [copyLabel_eq_iff] at hxy hz ⊢
  have ha := hz (i,a) (by omega)
  intro u hu
  rcases u with ⟨j,b⟩
  by_cases h : (j,b) = (i,a)
  · cases Prod.mk.inj h with
    | intro h1 h2 =>
      subst j; subst b
      simp [copySwap,ha.1,ha.2]
  · have hlt : rank (j,b) < n := by
      have hne : rank (j,b) ≠ n := fun he => h (hinj (he.trans hr.symm))
      omega
    have hx := hz (j,b) hu
    have hy := hxy (j,b) hlt
    constructor
    · by_cases hj : j=i
      · subst j
        have hb : b ≠ a := by intro hb; subst b; exact h rfl
        have hxs : z.1 i b ≠ x.1 i a := by
          rw [hx.1]; exact fun he => hb ((x.1 i).injective he)
        have hys : z.1 i b ≠ y.1 i a := by
          rw [hx.1,hy.1]; exact fun he => hb ((y.1 i).injective he)
        simp only [copySwap,if_pos rfl,if_true,Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hxs hys]
        exact hx.1.trans hy.1
      · simp [copySwap,hj,hx.1,hy.1]
    · simp [copySwap,h,hx.2,hy.2]

theorem copySwap_reverse (i : I) (a s t : X) (c d : Q) :
    copySwap i a s t c d = copySwap i a t s d c := by
  funext ω
  simp only [copySwap,Equiv.swap_comm s t,Equiv.swap_comm c d]

variable [Fintype I] [Fintype X] [Fintype Q]

theorem copySwap_maps_fiber (rank : I × X → ℕ) (hinj : Function.Injective rank)
    (n : ℕ) (i : I) (a : X) (hr : rank (i,a) = n)
    (x y : CopySample I X Q)
    (hxy : copyLabel rank n x = copyLabel rank n y) :
    (univ.filter fun z => copyLabel rank (n+1) z = copyLabel rank (n+1) x).map
      (copySwapEquiv i a (x.1 i a) (y.1 i a) (x.2 (i,a)) (y.2 (i,a))).toEmbedding =
      univ.filter (fun z => copyLabel rank (n+1) z = copyLabel rank (n+1) y) := by
  classical
  let e := copySwapEquiv i a (x.1 i a) (y.1 i a) (x.2 (i,a)) (y.2 (i,a))
  ext z
  simp only [mem_map,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact copySwap_label rank hinj n i a hr x y w hxy hw
  · intro hz
    refine ⟨e z,?_,?_⟩
    · change copyLabel rank (n+1) (copySwap i a (x.1 i a) (y.1 i a)
        (x.2 (i,a)) (y.2 (i,a)) z) = _
      rw [copySwap_reverse i a (x.1 i a) (y.1 i a) (x.2 (i,a)) (y.2 (i,a))]
      exact copySwap_label rank hinj n i a hr y x z hxy.symm hz
    · change e (e z) = z
      exact copySwap_involutive _ _ _ _ _ _ z

theorem copyLabel_no_step (rank : I × X → ℕ) (n : ℕ)
    (hn : ∀ u, rank u ≠ n) (x y : CopySample I X Q)
    (hxy : copyLabel rank n x = copyLabel rank n y) :
    copyLabel rank (n+1) x = copyLabel rank (n+1) y := by
  rw [copyLabel_eq_iff] at hxy ⊢
  intro u hu
  exact hxy u (by have := hn u; omega)

#print axioms copySwap_maps_fiber
#print axioms copyLabel_no_step
end
end RosWeighted
