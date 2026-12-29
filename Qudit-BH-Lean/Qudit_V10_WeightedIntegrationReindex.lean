/- The padded word indexing and standard site-letter indexing agree exactly. -/
import Qudit_V10_WeightedIntegrationCompare
open scoped BigOperators
namespace QuditWeightedIntegration
open Classical QuditBlockTrace QuditVacuum62 QuditWeightedConcrete
open QuditLemma61 QuditLemma61.Stage2 QuditLemma61.Stage3
noncomputable section
variable {ν : Type*} [Fintype ν] {m r : ℕ}
local notation "W" => BW ν m r

def wordsOfPos {α : Type*} : (n : ℕ) → (Fin n → α) → QuditFourth.Words α n
  | 0, _ => PUnit.unit
  | n+1, f => (f 0, wordsOfPos n (fun i => f i.succ))

@[simp] theorem atPos_wordsOfPos {α : Type*} (n : ℕ) (f : Fin n → α) (j : Fin n) :
    atPos n (wordsOfPos n f) j = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · exact ih (fun i => f i.succ) j

theorem siteLetterFin_injective_valid (blk : ν → Fin r) (w z : W)
    (hw : Valid blk w) (hz : Valid blk z) (he : siteLetterFin blk w = siteLetterFin blk z) :
    w = z := by
  apply atPos_injective r
  funext j
  let v := (atPos r w j).1
  have hv : blk v = j := hw j
  have h : siteLetterFin blk w v = siteLetterFin blk z v := congrFun he v
  unfold siteLetterFin at h
  simp only [hv] at h
  change (if v = v then some (atPos r w j).2 else none) =
    (if (atPos r z j).1 = v then some (atPos r z j).2 else none) at h
  simp only [if_true] at h
  by_cases hzv : (atPos r z j).1 = v
  · rw [if_pos hzv,Option.some.injEq] at h
    exact Prod.ext hzv.symm h
  · simp [hzv] at h

theorem valid_siteLetterFin_surjective (blk : ν → Fin r) (s : ν → Option (Fin m))
    (hs : ∀ j : Fin r, OneInBlock (fiber blk j) s) :
    ∃ w : W, Valid blk w ∧ siteLetterFin blk w = s := by
  choose v hv hv' hv'' using hs
  have hblock (j : Fin r) : blk (v j) = j := by simpa [fiber] using hv j
  have hsome (j : Fin r) : (s (v j)).isSome := by
    cases he : s (v j)
    · exact False.elim (hv' j he)
    · simp
  let f : Fin r → ν × Fin m := fun j => (v j, (s (v j)).get (hsome j))
  let w := wordsOfPos r f
  have hw : Valid blk w := by
    intro j
    simp [w,f,hblock j]
  refine ⟨w,hw,?_⟩
  funext u
  unfold siteLetterFin
  simp only [w,atPos_wordsOfPos,f]
  by_cases he : v (blk u) = u
  · rw [if_pos he]
    have hh : some ((s (v (blk u))).get (hsome (blk u))) = s (v (blk u)) := by
      exact Option.some_get _
    rw [hh,he]
  · rw [if_neg he]
    symm
    exact hv'' (blk u) u (by simp [fiber]) (Ne.symm he)

/-- Standard site-letter arrays are in bijection with valid padded words. -/
def validWordEquiv (blk : ν → Fin r) :
    {w : W // Valid blk w} ≃ {s : ν → Option (Fin m) // ∀ j : Fin r, OneInBlock (fiber blk j) s} :=
  Equiv.ofBijective
    (fun w => ⟨siteLetterFin blk w.val, valid_oneInBlock blk w.val w.property⟩)
    ⟨fun w z h => Subtype.ext (siteLetterFin_injective_valid blk w.val z.val
      w.property z.property (congrArg Subtype.val h)),
      fun s => by
        obtain ⟨w,hw,he⟩ := valid_siteLetterFin_surjective blk s.val s.property
        exact ⟨⟨w,hw⟩,Subtype.ext he⟩⟩

theorem wordSupport_letterFin (blk : ν → Fin r) (w : W) :
    wordSupport blk w = Finset.univ.filter (fun v => siteLetterFin blk w v ≠ none) := by
  ext v
  simp only [wordSupport,Finset.mem_filter,Finset.mem_univ,true_and]
  exact support_letterFin blk w v

/-- Sum over the padded word type, when the summand vanishes at invalid words,
    equals the sum over the standard transversal assignments. -/
theorem reindex_sum {E : Type*} [AddCommMonoid E] (blk : ν → Fin r)
    (g : W → E) (hzero : ∀ w, ¬ Valid blk w → g w = 0) :
    ∑ w, g w =
      ∑ s : {s : ν → Option (Fin m) // ∀ j : Fin r, OneInBlock (fiber blk j) s},
        g ((validWordEquiv blk).symm s).val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (Valid blk)]
  have hz : ∑ w : {w : W // ¬ Valid blk w}, g w.val = 0 :=
    Finset.sum_eq_zero (fun w _ => hzero w.val w.property)
  rw [hz,add_zero]
  exact Fintype.sum_equiv (validWordEquiv blk) _ _
    (fun w => by simp)

#print axioms reindex_sum
#print axioms validWordEquiv
end
end QuditWeightedIntegration
