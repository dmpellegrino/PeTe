import FarmerJohnson.IntegralScaledObstruction

/-! Realization of arbitrary shrinking finite blocks in the c₀ sum, together
with the actual ℓ₂ sum-valued map. The origin is kept as a separate label. -/
open scoped NNReal ENNReal Topology
open Filter
namespace FarmerJohnson.IntegralBlock
noncomputable section

variable {E V : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, NormedSpace ℝ (E j)] [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)]
variable {S : ℕ → Type*}

def wedgeZero : cZeroBlocks (E := E) := ⟨0, by simp [cZeroBlocks]⟩

def wedgePoint (t : ℕ → ℝ) (e : ∀ j, S j → E j) :
    Option (Σ j, S j) → cZeroBlocks (E:=E)
  | none => wedgeZero
  | some a => cZeroInsert a.1 (t a.1 • e a.1 a.2)

def wedgeImage (t : ℕ → ℝ) (f : ∀ j, S j → V j) :
    Option (Σ j, S j) → lp V 2
  | none => 0
  | some a => lp.single 2 a.1 (t a.1 • f a.1 a.2)

theorem wedgePoint_none_dist (t : ℕ → ℝ) (e : ∀ j, S j → E j) (a : Σ j, S j) :
    dist (wedgePoint t e none) (wedgePoint t e (some a)) = ‖t a.1 • e a.1 a.2‖ := by
  change dist (0 : lp E ∞) (lp.single ∞ a.1 (t a.1 • e a.1 a.2)) = _
  rw [dist_zero_left, lp.norm_single (by simp : 0 < (∞ : ENNReal))]

theorem wedgePoint_same_dist (t : ℕ → ℝ) (e : ∀ j, S j → E j) (j : ℕ) (a b : S j) :
    dist (wedgePoint t e (some ⟨j,a⟩)) (wedgePoint t e (some ⟨j,b⟩)) =
      dist (t j • e j a) (t j • e j b) :=
  (cZeroInsert_isometry (E:=E) j).dist_eq _ _

theorem wedgePoint_cross_dist (t : ℕ → ℝ) (e : ∀ j, S j → E j) (i j : ℕ)
    (hij : i ≠ j) (a : S i) (b : S j) :
    dist (wedgePoint t e (some ⟨i,a⟩)) (wedgePoint t e (some ⟨j,b⟩)) =
      max ‖t i • e i a‖ ‖t j • e j b‖ :=
  cZero_dist_single_cross i j hij _ _

theorem wedgePoint_injective (t : ℕ → ℝ) (ht : ∀ j, 0 < t j)
    (e : ∀ j, S j → E j) (he : ∀ j, Function.Injective (e j)) (hne : ∀ j a, e j a ≠ 0) :
    Function.Injective (wedgePoint t e) := by
  intro a b hab
  have hzero : dist (wedgePoint t e a) (wedgePoint t e b) = 0 := dist_eq_zero.mpr hab
  have hp : ∀ j a, 0 < ‖t j • e j a‖ := fun j a => by
    rw [norm_smul, Real.norm_of_nonneg (ht j).le]
    exact mul_pos (ht j) (norm_pos_iff.mpr (hne j a))
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      rw [wedgePoint_none_dist] at hzero
      exact False.elim ((hp b.1 b.2).ne' hzero)
  | some a =>
    cases b with
    | none =>
      rw [dist_comm, wedgePoint_none_dist] at hzero
      exact False.elim ((hp a.1 a.2).ne' hzero)
    | some b =>
      rcases a with ⟨i,a⟩
      rcases b with ⟨j,b⟩
      by_cases h : i=j
      · subst j
        rw [wedgePoint_same_dist, dist_smul₀, Real.norm_of_nonneg (ht i).le] at hzero
        have heq : dist (e i a) (e i b) = 0 := (mul_eq_zero.mp hzero).resolve_left (ht i).ne'
        have hh := he i (dist_eq_zero.mp heq)
        subst b
        rfl
      · rw [wedgePoint_cross_dist t e i j h] at hzero
        exact False.elim ((hp i a).not_le ((le_max_left _ _).trans_eq hzero))

def wedgeSet (t : ℕ → ℝ) (e : ∀ j, S j → E j) : Set (cZeroBlocks (E:=E)) :=
  Set.range (wedgePoint t e)

def wedgeEncode (t : ℕ → ℝ) (e : ∀ j, S j → E j) (a : Option (Σ j, S j)) :
    wedgeSet t e := ⟨wedgePoint t e a,⟨a,rfl⟩⟩

def wedgeDecode (t : ℕ → ℝ) (e : ∀ j, S j → E j) (x : wedgeSet t e) :
    Option (Σ j, S j) := Classical.choose x.property

theorem wedgeEncode_decode (t : ℕ → ℝ) (e : ∀ j, S j → E j) (x : wedgeSet t e) :
    wedgeEncode t e (wedgeDecode t e x) = x :=
  Subtype.ext (Classical.choose_spec x.property)

theorem wedgeDecode_encode (t : ℕ → ℝ) (e : ∀ j, S j → E j)
    (h : Function.Injective (wedgePoint t e)) (x : Option (Σ j, S j)) :
    wedgeDecode t e (wedgeEncode t e x) = x :=
  h (Classical.choose_spec (wedgeEncode t e x).property)

def wedgeMap (t : ℕ → ℝ) (e : ∀ j, S j → E j) (f : ∀ j, S j → V j)
    (x : wedgeSet t e) : lp V 2 := wedgeImage t f (wedgeDecode t e x)

theorem wedgeMap_encode (t : ℕ → ℝ) (e : ∀ j, S j → E j) (f : ∀ j, S j → V j)
    (h : Function.Injective (wedgePoint t e)) (x : Option (Σ j, S j)) :
    wedgeMap t e f (wedgeEncode t e x) = wedgeImage t f x := by
  rw [wedgeMap,wedgeDecode_encode t e h]

theorem wedgeSet_compact_countable [∀ j, Fintype (S j)]
    (t : ℕ → ℝ) (e : ∀ j, S j → E j)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ j a, ‖t j • e j a‖ ≤ r j) (hr0 : ∀ j, 0 ≤ r j) :
    IsCompact (wedgeSet t e) ∧ (wedgeSet t e).Countable := by
  let B (j : ℕ) : Set (cZeroBlocks (E:=E)) :=
    {wedgeZero} ∪ Set.range (fun a : S j => cZeroInsert j (t j • e j a))
  have hB : ∀ j, (B j).Finite := fun j => (Set.finite_singleton _).union (Set.finite_range _)
  have ho : ∀ j, wedgeZero ∈ B j := fun j => Or.inl rfl
  have hd : ∀ j x, x ∈ B j → dist x wedgeZero ≤ r j := by
    intro j x hx
    rcases hx with h | ⟨a,ha⟩
    · have he : x = wedgeZero := h
      rw [he,dist_self]
      exact hr0 j
    · rw [← ha,dist_comm]
      exact (wedgePoint_none_dist t e ⟨j,a⟩).trans_le (hb j a)
  have h := shrinking_union_compact wedgeZero B hB ho r hr hd
  have heq : (⋃ j, B j) = wedgeSet t e := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
      rcases hj with hz | ⟨a,ha⟩
      · exact ⟨none,hz.symm⟩
      · exact ⟨some ⟨j,a⟩,ha⟩
    · rintro ⟨a,rfl⟩
      cases a with
      | none => exact Set.mem_iUnion.mpr ⟨0,ho 0⟩
      | some a => exact Set.mem_iUnion.mpr ⟨a.1,Or.inr ⟨a.2,rfl⟩⟩
  rwa [heq] at h

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.wedgePoint_none_dist
#print axioms FarmerJohnson.IntegralBlock.wedgePoint_same_dist
#print axioms FarmerJohnson.IntegralBlock.wedgePoint_cross_dist
#print axioms FarmerJohnson.IntegralBlock.wedgePoint_injective
#print axioms FarmerJohnson.IntegralBlock.wedgeEncode_decode
#print axioms FarmerJohnson.IntegralBlock.wedgeDecode_encode
#print axioms FarmerJohnson.IntegralBlock.wedgeMap_encode
#print axioms FarmerJohnson.IntegralBlock.wedgeSet_compact_countable
