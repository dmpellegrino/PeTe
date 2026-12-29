import Ratios
namespace TypicalBH.Moments
open Finset MeasureTheory TypicalBH.Torus
open scoped ComplexConjugate
variable {n k m : ℕ} {Λ : Finset (Fin n → ℕ)}
abbrev Tuple (Λ : Finset (Fin n → ℕ)) (k : ℕ) := Fin k → ↥Λ
def total (t : Tuple Λ k) (j : Fin n) := ∑ i, (t i).val j

/-- A decomposition of one exponent is encoded by assigning its units to boxes. -/
lemma assign {b : ℕ} (f : Fin k → ℕ) (hf : ∑ i, f i = b) :
    ∃ g : Fin b → Fin k, ∀ i, Fintype.card {x // g x = i} = f i := by
  let e : Fin b ≃ (Σ i, Fin (f i)) := Fintype.equivOfCardEq (by
    simp [Fintype.card_sigma, hf])
  refine ⟨fun x => (e x).1, fun i => ?_⟩
  let d : {x : (Σ j, Fin (f j)) // x.1 = i} ≃ Fin (f i) :=
    { toFun := fun x => Fin.cast (congrArg f x.property) x.val.2
      invFun := fun y => ⟨⟨i,y⟩,rfl⟩
      left_inv := by rintro ⟨⟨j,u⟩,h⟩; change j = i at h; subst j; rfl
      right_inv := fun _ => rfl }
  let c := Equiv.subtypeEquivOfSubtype (p := fun x => x.1 = i) e
  exact (Fintype.card_congr (c.trans d)).trans (Fintype.card_fin _)

lemma multiplicity (hd : ∀ a : ↥Λ, ∑ j, a.val j = m) (t : Tuple Λ k) :
    Fintype.card {u : Tuple Λ k // total u = total t} ≤ k^(m*k) := by
  let S := {u : Tuple Λ k // total u = total t}
  have aux (u : S) (j : Fin n) : ∃ g : Fin (total t j) → Fin k,
      ∀ i, Fintype.card {x // g x = i} = (u.val i).val j :=
    assign (fun i => (u.val i).val j) (congrFun u.property j)
  choose g hg using aux
  let enc : S → ((Σ j, Fin (total t j)) → Fin k) := fun u x => g u x.1 x.2
  have hin : Function.Injective enc := by
    intro u v h
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext j
    have he : g u j = g v j := funext fun l => congrFun h ⟨j,l⟩
    rw [← hg u j i, ← hg v j i, he]
  have ht : ∑ j, total t j = m*k := by
    unfold total
    rw [sum_comm]
    simp [hd, mul_comm]
  simpa [Fintype.card_fun, Fintype.card_sigma, ht] using Fintype.card_le_of_injective enc hin
#print axioms multiplicity
noncomputable section
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
def freq (t : Tuple Λ k) (j : Fin n) : ℤ := total t j
def Q (Λ : Finset (Fin n → ℕ)) (z : T n) : ℂ := ∑ i : ↥Λ, ∏ j, (z j : ℂ) ^ i.val j

lemma Qpow (z : T n) :
    Q Λ z ^ k = P (freq (Λ := Λ) (k := k)) (fun _ => 1) z := by
  unfold Q P
  rw [Fintype.sum_pow]
  apply sum_congr rfl
  intro t _
  rw [prod_comm, one_mul]
  change _ = Circle.coeHom (∏ j, z j ^ freq t j)
  rw [map_prod]
  apply prod_congr rfl
  intro j _
  unfold freq total
  rw [zpow_natCast, map_pow, ← Finset.prod_pow_eq_pow_sum]
  rfl

theorem uniformMoment (hd : ∀ a : ↥Λ, ∑ j, a.val j = m) (k : ℕ) :
    (∫ z, ‖Q Λ z‖^(2*k) ∂μ n) ≤ (k:ℝ)^(m*k) * (Λ.card:ℝ)^k := by
  classical
  let e := freq (Λ := Λ) (k := k)
  have h := expansion e (fun _ => 1) 0
  have h0 (z : T n) : X 0 z = 1 := by simp [X]
  have eq (i j : Tuple Λ k) : e i = e j ↔ total j = total i := by
    constructor
    · intro he
      funext l
      exact Int.ofNat_injective (congrFun he.symm l)
    · intro he
      funext l
      exact congrArg Int.ofNat (congrFun he.symm l)
  simp only [h0, map_one, mul_one, integral_complex_ofReal, sub_eq_zero, eq] at h
  have count : (∫ z, ‖Q Λ z‖^(2*k) ∂μ n) =
      ∑ i : Tuple Λ k, (Fintype.card {j : Tuple Λ k // total j = total i} : ℝ) := by
    simp_rw [Nat.mul_comm 2 k, pow_mul, ← norm_pow _ k, Qpow]
    apply Complex.ofReal_injective
    rw [h]
    simp [Fintype.card_subtype, sum_boole]
  rw [count]
  refine (sum_le_sum fun i _ => (show (Fintype.card {j : Tuple Λ k // total j = total i} : ℝ)
    ≤ (k:ℝ)^(m*k) by exact_mod_cast multiplicity hd i)).trans_eq ?_
  simp [Tuple, mul_comm]
#print axioms uniformMoment
end
end TypicalBH.Moments

