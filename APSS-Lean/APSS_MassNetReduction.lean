module
public import APSS_SupportNet
public section
open scoped BigOperators
namespace APSS
set_option maxHeartbeats 1000000

/-- A fixed family of nets for every support, independent of the tested matrix.
The empty support is excluded in the connected mass tests. -/
theorem exists_support_nets {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p R : ℝ} (hp : 1 ≤ p) (hR : 0 < R) :
    ∃ N : Finset ι → Finset (ι → ℝ),
      ∀ S : Finset ι, S.Nonempty →
        (N S).card ≤ 5^S.card ∧
        (∀ z ∈ N S, supportedCappedBall S p (R/(S.card:ℝ)) z) ∧
        ∀ x, supportedCappedBall S p (R/(S.card:ℝ)) x →
          ∃ z ∈ N S, supportedCappedBall S p (R/(S.card:ℝ)) (fun i => 2*(x i-z i)) := by
  classical
  have H (S : Finset ι) : ∃ N : Finset (ι → ℝ), S.Nonempty →
        N.card ≤ 5^S.card ∧
        (∀ z ∈ N, supportedCappedBall S p (R/(S.card:ℝ)) z) ∧
        ∀ x, supportedCappedBall S p (R/(S.card:ℝ)) x →
          ∃ z ∈ N, supportedCappedBall S p (R/(S.card:ℝ)) (fun i => 2*(x i-z i)) := by
    by_cases hs : S.Nonempty
    · have hs0 : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
      obtain ⟨N,hN⟩ := exists_supportedCappedBall_halfNet S hp (div_pos hR hs0)
      exact ⟨N,fun _ => hN⟩
    · exact ⟨∅,fun h => (hs h).elim⟩
  choose N hN using H
  exact ⟨N,hN⟩

/-- A single connected column-side net controls all its continuous tests. -/
theorem columnMassTests_from_nets {m n : ℕ} (B M : Fin m → Fin n → ℝ)
    {p v R V : ℝ} (hp : 0 < p) (hR : 0 < R)
    (N : Finset (Fin n) → Finset (Fin n → ℝ))
    (hcover : ∀ S : Finset (Fin n), S.Nonempty →
      ∀ x, supportedCappedBall S p (R/(S.card:ℝ)) x →
        ∃ z ∈ N S, supportedCappedBall S p (R/(S.card:ℝ)) (fun i => 2*(x i-z i)))
    (hnet : ∀ S : Finset (Fin n), S.Nonempty → CutConnected (columnNeighbors B) S →
      ∀ z ∈ N S, ∀ y, cappedPowerBall v (R/(S.card:ℝ)) y → |massBilinear M z y| ≤ V) :
    columnMassTests B M p v R (2*V) := by
  intro S hs hconn x y hxs hx hy hxc hyc
  exact supportNet_bilinear_bound M S hp (by positivity : 0 ≤ R/(S.card:ℝ)) (N S)
    (hcover S hs) y V (fun z hz => hnet S hs hconn z hz y ⟨hy,hyc⟩)
    x ⟨hxs,hx,hxc⟩

/-- A fixed pair of families of capped half-nets, depending only on exponents
and support size, reduces the entire operator estimate to the uniform bound
on the finitely indexed one-sided tests. -/
theorem exists_connected_mass_net_reduction {m n : ℕ}
    {p q u : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) (hu : 0 < u) :
    let t := p/(p-1)
    let v := q/(q-1)
    let R := Real.exp ((1-q/2)*u/2)
    ∃ (Nc : Finset (Fin n) → Finset (Fin n → ℝ))
      (Nr : Finset (Fin m) → Finset (Fin m → ℝ)),
    (∀ S : Finset (Fin n), S.Nonempty →
      (Nc S).card ≤ 5^S.card ∧ ∀ z ∈ Nc S, supportedCappedBall S p (R/(S.card:ℝ)) z) ∧
    (∀ S : Finset (Fin m), S.Nonempty →
      (Nr S).card ≤ 5^S.card ∧ ∀ z ∈ Nr S, supportedCappedBall S v (R/(S.card:ℝ)) z) ∧
    ∀ (B M : Fin m → Fin n → ℝ) (V : ℝ),
      0 ≤ V → (∀ i j, B i j = 0 → M i j = 0) →
      (∀ j, ((columnSupport B j).card : ℝ) ≤ Real.exp (2*q*u)) →
      (∀ i, ((rowSupport B i).card : ℝ) ≤ Real.exp (2*t*u)) →
      (∀ S : Finset (Fin n), S.Nonempty → CutConnected (columnNeighbors B) S →
        ∀ z ∈ Nc S, ∀ y, cappedPowerBall v (R/(S.card:ℝ)) y → |massBilinear M z y| ≤ V) →
      (∀ S : Finset (Fin m), S.Nonempty →
        CutConnected (columnNeighbors (fun j i => B i j)) S →
        ∀ z ∈ Nr S, ∀ x, cappedPowerBall p (R/(S.card:ℝ)) x →
          |massBilinear (fun j i => M i j) z x| ≤ V) →
      matrixOperator p q M ≤ 48*(t/(1-q/2))^(1/q)*V := by
  intro t v R
  have hq : 1 < q := hp.trans_le hpq
  have hqv : q.HolderConjugate v := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have hv : 1 ≤ v := hqv.symm.lt.le
  have hR : 0 < R := Real.exp_pos _
  obtain ⟨Nc,hNc⟩ := exists_support_nets (ι := Fin n) hp.le hR
  obtain ⟨Nr,hNr⟩ := exists_support_nets (ι := Fin m) hv hR
  refine ⟨Nc,Nr,fun S hs => ⟨(hNc S hs).1,(hNc S hs).2.1⟩,
    fun S hs => ⟨(hNr S hs).1,(hNr S hs).2.1⟩,?_⟩
  intro B M V hV hSupport hcol hrow hC hRr
  have htests₁ := columnMassTests_from_nets B M (by linarith : 0 < p) hR Nc
    (fun S hs => (hNc S hs).2.2) hC
  have htests₂ := columnMassTests_from_nets (fun j i => B i j) (fun j i => M i j)
    hqv.right_pos hR Nr (fun S hs => (hNr S hs).2.2) hRr
  have H := connected_mass_manuscript B M hp hpq hq2 hu (V := 2*V)
    (by positivity) hSupport hcol hrow htests₁ htests₂
  convert H using 1 <;> ring

#print axioms exists_support_nets
#print axioms columnMassTests_from_nets
#print axioms exists_connected_mass_net_reduction
end APSS
