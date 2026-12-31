import RosWeightedIncidenceGlobal
open Finset
namespace RosWeighted
noncomputable section

theorem incidence_constants (p d : ℝ) (hp : 2 < p) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∃ k0 : ℕ, 5 ≤ k0 ∧
      16*(2+p/d) ≤ 2*(k0:ℝ) ∧
      16*(2+(p-1)/d) ≤ C ∧
      4 ≤ d*Real.log (2*(k0:ℝ)) ∧
      Real.log 2 ≤ (d/8)*Real.log (k0:ℝ) := by
  let C := 16*(2+(p-1)/d)
  let v := max (4/d) (8*Real.log 2/d)
  obtain ⟨k0,hk0⟩ := exists_nat_ge (max (5:ℝ) (max (16*(2+p/d)) (Real.exp v)))
  have h5 : (5:ℝ) ≤ k0 := (le_max_left _ _).trans hk0
  have hr := (le_max_left (16*(2+p/d)) (Real.exp v)).trans ((le_max_right (5:ℝ) _).trans hk0)
  have hev := (le_max_right (16*(2+p/d)) (Real.exp v)).trans ((le_max_right (5:ℝ) _).trans hk0)
  have hlog := Real.log_le_log (Real.exp_pos v) hev
  rw [Real.log_exp v] at hlog
  have hd4 := (div_le_iff₀ hd).mp ((le_max_left (4/d) (8*Real.log 2/d)).trans hlog)
  have hd8 := (div_le_iff₀ hd).mp ((le_max_right (4/d) (8*Real.log 2/d)).trans hlog)
  have hlog2 : Real.log (k0:ℝ) ≤ Real.log (2*(k0:ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hC : 0 < C := by
    dsimp [C]
    have hpd : 0 ≤ (p-1)/d := div_nonneg (by linarith) hd.le
    linarith
  refine ⟨C,hC,k0,by exact_mod_cast h5,by linarith,le_rfl,?_,?_⟩
  · exact hd4.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hlog2 hd.le)
  · linarith [show Real.log (k0:ℝ)*d = d*Real.log (k0:ℝ) by ring]

/-- Complete large-entry incidence lemma, for every even threshold r=2k,
with all list targets simultaneously controlled. The bad event has mass
at most 1/8; the constants depend only on p and d=1-2*gamma. -/
theorem RosenthalV48_incidence (p d : ℝ) (hp : 2 < p) (hd : 0 < d) (hd1 : d < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ k0 : ℕ, 0 < k0 ∧
    ∀ (M J : ℕ) (hM : 0 < M) (l : Fin J → ℕ)
      (hl : ∀ j, 0 < l j) (hdiv : ∀ j, l j ∣ M)
      (q : (j : Fin J) → Fin M → Fin (l j))
      (hq : ∀ j a, (univ.filter fun s => q j s = a).card = M/l j)
      (hL : ∑ j, l j ≤ M),
      ∃ E : Finset (Fin J → Equiv.Perm (Fin M)), RosUnion.mass E ≤ 1/8 ∧
        ∀ π ∉ E, ∀ k ≥ k0, ∀ A : (j : Fin J) → Finset (Fin (l j)),
          targetDensity A ≤ (2*(k:ℝ))^(1-d) →
          ((univ.filter fun s : Fin M => 2*k ≤
            (hitLists (fun j => liftedTarget (q j) (A j)) π s).card).card : ℝ) ≤
            C*((M:ℝ)*targetDensity A/(2*(k:ℝ))^(p+1) +
              (targetSize (tailTarget k A):ℝ)/(2*(k:ℝ))) := by
  obtain ⟨C,hC,k0,hk0,hr,hC',hlog,hlog2⟩ := incidence_constants p d hp hd
  refine ⟨C,hC,k0,by omega,?_⟩
  intro M J hM l hl hdiv q hq hL
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  refine ⟨allIncidenceFailure q p d C k0,?_,?_⟩
  · have h := allIncidenceFailure_mass q hM hl hdiv hq hL p d C hp hd hd1 k0
      (by omega) hr hC' hlog hlog2
    refine h.trans ?_
    have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) ≤ 1) hk0
    norm_num at hpow
    linarith
  · exact fun π hπ => incidence_good_of_not_failure q p d C hC.le k0 π hπ

#print axioms RosenthalV48_incidence
end
end RosWeighted
