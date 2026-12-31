import RosWeightedGeometricNetAssembly
open Finset
namespace RosWeighted
noncomputable section
variable {J M : ℕ} {l : Fin J → ℕ} {K Q : Type} [NormedField K] [NormedSpace ℝ K]
  [Fintype Q] [DecidableEq Q] [Nonempty Q]

def listSampleRows (q : (j : Fin J) → Fin M → Fin (l j)) (phase : Q → K)
    (ω : RowSample (Fin J) (Fin M) Q) (g : (j : Fin J) → Fin (l j) → K) (s : Fin M) : K :=
  ∑ j, phase (ω.2 (j,s))*g j (q j (ω.1 j s))

theorem listSampleRows_smul (q : (j : Fin J) → Fin M → Fin (l j)) (phase : Q → K)
    (ω : RowSample (Fin J) (Fin M) Q) [SMulCommClass ℝ K K] (a : ℝ) (g : (j : Fin J) → Fin (l j) → K) (s : Fin M) :
    listSampleRows q phase ω (a • g) s = a • listSampleRows q phase ω g s := by
  unfold listSampleRows
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [Pi.smul_apply]
  exact (smul_comm a (phase (ω.2 (j,s))) _).symm

theorem listSampleRows_sub (q : (j : Fin J) → Fin M → Fin (l j)) (phase : Q → K)
    (ω : RowSample (Fin J) (Fin M) Q) (g h : (j : Fin J) → Fin (l j) → K) (s : Fin M) :
    listSampleRows q phase ω (g-h) s = listSampleRows q phase ω g s-listSampleRows q phase ω h s := by
  unfold listSampleRows
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  exact mul_sub _ _ _

theorem balanced_listMoment (hM : 0 < M) (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M)
    (q : (j : Fin J) → Fin M → Fin (l j))
    (hq : ∀ j a, (univ.filter fun s => q j s = a).card = M/l j)
    (g : (j : Fin J) → Fin (l j) → K) (p : ℝ) :
    ∑ j, (∑ x, ‖g j (q j x)‖^p)/(M:ℝ) = listMoment p g := by
  unfold listMoment
  apply sum_congr rfl
  intro j hj
  exact balanced_mean hM (hl j) (hd j) (q j) (hq j) (fun x => ‖g j x‖^p)

theorem listSampleRows_concentration (hM : 0 < M) (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M)
    (q : (j : Fin J) → Fin M → Fin (l j))
    (hq : ∀ j a, (univ.filter fun s => q j s = a).card = M/l j)
    (phase : Q → K) (hphase : ∀ a, ‖phase a‖=1)
    (g : (j : Fin J) → Fin (l j) → K) (hV : listMoment 2 g ≤ 1)
    (p H r : ℝ) (hp : 1 ≤ p) (hH : 0 < H) (hr : 0 < r) (s : Fin M)
    [Nonempty (Fin M)] :
    RosUnion.mass (univ.filter fun ω : RowSample (Fin J) (Fin M) Q =>
      r ≤ |rowAverage (truncatedNormPower p H) (listSampleRows q phase ω g) -
        (∑ z : RowSample (Fin J) (Fin M) Q, truncatedNormPower p H (listSampleRows q phase z g s))/
          (Fintype.card (RowSample (Fin J) (Fin M) Q):ℝ)|) ≤
      2*Real.exp (-(M:ℝ)*r^2/(32*(p*H^(p-1))^2)) := by
  classical
  have hV' : ∑ j, (∑ x, ‖g j (q j x)‖^2)/(M:ℝ) ≤ 1 := by
    simp_rw [← Real.rpow_two]
    exact (balanced_listMoment hM hl hd q hq g 2).trans_le hV
  have hbudget : ∑ u : Fin J × Fin M, ‖g u.1 (q u.1 u.2)‖^2 ≤ (M:ℝ) := by
    rw [Fintype.sum_prod_type]
    rw [← sum_div,div_le_iff₀ (by exact_mod_cast hM : 0 < (M:ℝ)),one_mul] at hV'
    exact hV'
  simpa only [Fintype.card_fin] using row_concentration
    (fun j a z => phase z*g j (q j a)) (fun u => ‖g u.1 (q u.1 u.2)‖)
    (fun _ => norm_nonneg _) (by intro i a z; simp [norm_mul,hphase])
    (by simpa using hbudget) (truncatedNormPower p H) (p*H^(p-1)) r (by positivity) hr
    (truncatedNormPower_lipschitz p H hp hH.le) s

theorem listSampleRows_variance [InnerProductSpace ℝ K] (hM : 0 < M) (hl : ∀ j, 0 < l j)
    (hd : ∀ j, l j ∣ M) (q : (j : Fin J) → Fin M → Fin (l j))
    (hq : ∀ j a, (univ.filter fun s => q j s = a).card = M/l j)
    (phase : Q → K) (hphase : ∀ a, ‖phase a‖=1) (τ : Equiv.Perm Q) (hτ : ∀ a, phase (τ a) = -phase a)
    (g : (j : Fin J) → Fin (l j) → K) (s : Fin M) [Nonempty (Fin M)] :
    moment 2 (fun ω : RowSample (Fin J) (Fin M) Q => ‖listSampleRows q phase ω g s‖) =
      listMoment 2 g := by
  classical
  have h := row_variance (fun j a z => phase z*g j (q j a)) τ (by
      intro i a z
      change phase (τ z)*g i (q i a) = -(phase z*g i (q i a))
      rw [hτ,neg_mul])
    (fun i a => ‖g i (q i a)‖^2) (by intro i a z; simp [norm_mul,hphase]) s
  unfold moment
  simp_rw [Real.rpow_two]
  change (∑ ω : RowSample (Fin J) (Fin M) Q, ‖sampledRow
      (fun j a z => phase z * g j (q j a)) ω s‖^2)/_ = _
  rw [h]
  simp_rw [← Real.rpow_two,Fintype.card_fin]
  exact balanced_listMoment hM hl hd q hq g 2

#print axioms listSampleRows_concentration
#print axioms listSampleRows_variance
end
end RosWeighted
