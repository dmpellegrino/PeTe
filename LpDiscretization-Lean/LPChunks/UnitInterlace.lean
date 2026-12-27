import LPChunks.PursuitMeans
import LPChunks.ProjectionGeometry
import LPChunks.BalancedRows

namespace PTInterlace
open scoped RealInnerProductSpace

variable {M J d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem initial_radius_le (J ω R T e : ℝ) (hj : 1 ≤ J)
    (hw : 0 < ω) (hw1 : ω ≤ 1/2) (hR : 1 ≤ R) (ht : 1 ≤ T)
    (he : 0 < e) (he1 : e ≤ 1) :
    let P := 40*J*ω^(-2:ℝ)*T*R
    1 ≤ P ∧ 2*R+((8*J/ω)/R)*R ≤ P/e := by
  intro P
  have hr : 0 < R := by linarith
  have hj0 : 0 < J := by linarith
  have ht0 : 0 < T := by linarith
  have hb : 1 ≤ 8*J/ω := (le_div_iff₀ hw).2 (by linarith)
  have h : 2*R+8*J/ω ≤ P := by
    calc
      _ ≤ 3*(8*J/ω)*R := by
        nlinarith [mul_le_mul_of_nonneg_right hb hr.le,
          mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 8*J/ω)]
      _ ≤ 5*(8*J/ω)*R*(T/ω) := by
        have h1 : 1 ≤ T/ω := (le_div_iff₀ hw).2 (by linarith)
        exact (show 3*(8*J/ω)*R ≤ 5*(8*J/ω)*R by gcongr; norm_num).trans
          (le_mul_of_one_le_right (by positivity) h1)
      _ = P := by
        unfold P
        rw [Real.rpow_neg hw.le,Real.rpow_two]
        field_simp
        ring
  have hp : 1 ≤ P := by linarith
  rw [div_mul_cancel₀ _ hr.ne']
  exact ⟨hp,h.trans ((le_div_iff₀ he).mpr (mul_le_of_le_one_right (by linarith) he1))⟩

/-- Unit-radius interlacing. The retained set, matrix and residual rows
are chosen before the test vector. Coefficients are indexed by occurrences. -/
theorem interlace_unit (a : Fin M → E) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hM : 0 < M) (hJ : 0 < J) (q R e ω : ℝ) (hq : 2 ≤ q) (hR : 1 ≤ R)
    (he : 0 < e) (he1 : e ≤ 1) (hw : 0 < ω) (hw1 : ω ≤ 1/2) :
    let L := max 2 (1/(4*e))
    let T := 2^(2*J-1)*L
    let r := 8*q*(J:ℝ)
    let P := 40*(J:ℝ)*ω^(-2:ℝ)*T*R
    ∃ (I : Finset (Fin M)) (B : Fin M → Fin M → ℝ) (D : Fin M → E),
      (1-ω)*(M:ℝ) ≤ (I.card:ℝ) ∧
      (∀ i j, B i j = B j i) ∧ (∀ i j, |B i j| ≤ 1) ∧
      (∀ i, ‖D i‖ ≤ Real.sqrt 3/(J:ℝ)) ∧
      (∀ i ∈ I, (∑ j, |if j ∈ I then B i j else 0|^r) ≤ P^r) ∧
      ∀ y : E, ‖y‖ ≤ 1 → (∑ i, |⟪a i,y⟫|^q) ≤ R^q →
        ∃ (n : ℕ) (i : ℕ → Fin M) (c : ℕ → ℝ) (u : E),
          (∀ k, i k ∈ I) ∧ (n:ℝ)*e^2 ≤ 1 ∧
          (∑ k ∈ Finset.range n, (c k)^2) ≤ 1 ∧
          (∑ k ∈ Finset.range n, |c k|) ≤ 1/e ∧ ‖u‖ ≤ 1 ∧
          (∑ j, |if j ∈ I then ⟪D j,u⟫ else 0|^(2*r)) ≤ (4*(P/e))^(2*r) ∧
          ∀ j ∈ I, |⟪a j,y⟫-(∑ k ∈ Finset.range n, c k*B j (i k))-⟪D j,u⟫| ≤ 5*e/2 := by
  classical
  intro L T r P
  let Q := interlaceLevelExponent q J
  let A := fun m : Fin (2*J) => 2^m.val*L
  have hL : 2 ≤ L := le_max_left _ _
  have hLp : 0 < L := by linarith
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  have hA (m) : 2 ≤ A m := hL.trans (le_mul_of_one_le_left hLp.le (one_le_pow₀ (by norm_num)))
  have hAT (m) : A m ≤ T := by
    apply mul_le_mul_of_nonneg_right _ hLp.le
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hQ := interlace_level_lower_bound q J hq hJ
  have hj : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have hj0 : 0 < (J:ℝ) := by linarith
  have hRp : 0 < R := by linarith
  have hqr : q ≤ r := by
    unfold r
    nlinarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ q by linarith)]
  have hr : 1 < r := by linarith
  have heL : 1/(4*L) ≤ e := by
    have hh := (div_le_iff₀ (by positivity : 0 < 4*e)).mp
      (show 1/(4*e) ≤ L from le_max_right _ _)
    apply (div_le_iff₀ (by positivity : 0 < 4*L)).mpr
    nlinarith
  obtain ⟨θ,H,v,lam,hθ,hdisc,hrows,hv,hlam,hcap,hfeas,hcol,hn,hm⟩ :=
    balanced_rows a ha hJ Q A R T ω hw hQ hA hAT hRp
  let I0 := Finset.univ.filter (fun i => (1/2:ℝ) ≤ θ i)
  obtain ⟨hsize,hret⟩ := interlace_initial_retained_card θ ω hdisc
  have hcross := interlace_balanced_cross_rows q hq hJ I0 H θ a v lam A T R ω
    hR hw hw1 hA hAT hret hrows hlam hcap hfeas hcol hn
  let U := fun i => (1/(J:ℝ)) • (∑ k : Fin J, v i (interlaceEvenLevel k))
  let V := fun i => (1/(J:ℝ)) • (∑ k : Fin J, v i (interlaceOddLevel k))
  let B := fun i j => (1/2:ℝ)*(⟪U i,V j⟫+⟪V i,U j⟫)
  let D := fun i => (1/2:ℝ) • (U i - V i)
  obtain ⟨I,hsub,hsizeI,hsym,habs,hrow⟩ :=
    interlace_cross_matrix_properties hJ I0 v r T R ω hr.le (by linarith)
      hRp hw hw1 hsize hv hcross
  have hgeo (i) := projection_means_geometry (a i) (v i) (ha i) H q R L e
    hq hJ hRp hLp heL (hfeas i) (hm i)
  have hsize' : (1-ω)*(M:ℝ) ≤ (I.card:ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M)) hsizeI
  have hI : I.Nonempty := Finset.card_pos.mp (by
    have h : 0 < (I.card:ℝ) := lt_of_lt_of_le
      (mul_pos (by linarith : 0 < 1-ω) (Nat.cast_pos.mpr hM)) hsize'
    exact_mod_cast h)
  refine ⟨I,B,fun i => (2:ℝ) • D i,hsize',hsym,habs,?_,hrow,?_⟩
  · intro i
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hh : ‖D i‖ ≤ Real.sqrt 3/(2*(J:ℝ)) := (hgeo i).1
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by field_simp; ring)
  intro y hy htest
  have hHy : (∑ j, |H y j|^q) ≤ R^q := by
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) htest
    rw [hrows,abs_mul,abs_of_nonneg (hθ i).1]
    exact Real.rpow_le_rpow (mul_nonneg (hθ i).1 (abs_nonneg _))
      (mul_le_of_le_one_left (abs_nonneg _) (hθ i).2) (by linarith)
  have hcap' (i m) : lam i m*(A m*R)^(Q m) ≤ 1 := by
    have hp : 0 < (A m*R)^(Q m) := Real.rpow_pos_of_pos (mul_pos (by linarith [hA m]) hRp) _
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) hp)).mp (hcap i m)
    nlinarith only [hh,mul_nonneg (hlam i m) hp.le]
  have hB : 1 ≤ 8*(J:ℝ)/ω := (le_div_iff₀ hw).2 (by linarith)
  have hinit := retained_initial_moment (by omega : 0 < 2*J) I H θ a v lam y
    q r (8*(J:ℝ)/ω) R R Q (fun m => A m*R) (by linarith) hqr hr.le hB hRp hRp
    hQ (fun m => (interlace_test_exponents q hq hJ m).1)
    (fun m => (interlace_test_exponents q hq hJ m).2)
    (fun m => le_mul_of_one_le_left hRp.le (by linarith [hA m]))
    (fun i hi => hret i (hsub hi)) (hrows y) hlam hcap' hfeas hcol hn hHy
  obtain ⟨hP,hscale⟩ := initial_radius_le _ _ _ _ _ hj hw hw1 hR ht he he1
  have hU (i) (_ : i ∈ I) : ‖U i‖ ≤ 1 :=
    interlace_unit_mean_norm hJ _ (fun _ => hv i _)
  have hV (i) (_ : i ∈ I) : ‖V i‖ ≤ 1 :=
    interlace_unit_mean_norm hJ _ (fun _ => hv i _)
  have htest' (i) (_ : i ∈ I) : |⟪a i,y⟫-⟪(1/2:ℝ) • (U i+V i),y⟫| ≤ e :=
    (hgeo i).2 y hHy
  have hin : (∑ j, |if j ∈ I then ⟪(1/2:ℝ) • (U j+V j),y⟫ else 0|^(2*r)) ≤ (P/e)^(2*r) := by
    have hpar (i) : ⟪(1/2:ℝ) • (U i+V i),y⟫ =
        ⟪(1/((2*J:ℕ):ℝ)) • (∑ m, v i m),y⟫ := parity_test_mean (v i) y
    simp_rw [hpar]
    exact hinit.trans (Real.rpow_le_rpow (by positivity) hscale (by linarith))
  simp only [real_inner_smul_left]
  have hout := pursuit_on_retained_means I hI U V y r P e hr he he1 hP hU hV hy
    (fun i => ⟪a i,y⟫) hrow hin htest'
  exact hout

#print axioms initial_radius_le
#print axioms interlace_unit
end PTInterlace

