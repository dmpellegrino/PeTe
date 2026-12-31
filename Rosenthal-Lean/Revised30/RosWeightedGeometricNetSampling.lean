import RosWeightedGeometricNetDyadic
open Finset
namespace RosWeighted
noncomputable section
variable {K Q : Type} [NormedField K] [NormedSpace ℝ K]
    [Fintype Q] [DecidableEq Q] [Nonempty Q]

def ListTailControl (p : ℝ) (phase : Q → K) : Prop :=
  ∃ H C : ℝ, 0 < H ∧ 0 ≤ C ∧
    ∀ (M J : ℕ) (hM : 0 < M) (l : Fin J → ℕ)
      (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M) (hmono : Antitone l)
      (hbudget : ∑ j, ((l j:ℝ)/M)^(1/(p-1)) ≤ 1)
      (q : (j : Fin J) → Fin M → Fin (l j))
      (hq : ∀ j a, (univ.filter fun s => q j s = a).card = M/l j),
      letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
      ∃ E : Finset (RowSample (Fin J) (Fin M) Q), RosUnion.mass E ≤ 1/4 ∧
        ∀ ω ∉ E, ∀ g : (j : Fin J) → Fin (l j) → K,
          listMoment 2 g ≤ 1 → ∀ m : ℕ,
            tailMoment p (H*((2:ℝ)^m)^(1-rosenthalGamma p))
              (fun s => ‖listSampleRows q phase ω g s‖) ≤
                C*(listMoment p g+((2:ℝ)^m)^(1-p*rosenthalGamma p))

def RowGaussianControl (p beta : ℝ) (phase : Q → K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
    ∃ c : ℝ, 0 < c ∧ ∀ {I X : Type} [Fintype I] [DecidableEq I]
      [Fintype X] [DecidableEq X] [Nonempty X] (v : I → X → K) (s : X) (V P : ℝ),
      V = ∑ i, (∑ x, ‖v i x‖^2)/(Fintype.card X:ℝ) →
      P = ∑ i, (∑ x, ‖v i x‖^p)/(Fintype.card X:ℝ) →
      V ≤ 1 → P ≤ c →
      |(∑ ω : RowSample I X Q, truncatedNormPower p H (sampledRow (fun i a z => phase z*v i a) ω s))/
        (Fintype.card (RowSample I X Q):ℝ)-beta*V^(p/2)| ≤ ε

set_option maxHeartbeats 600000 in
theorem sampling_conditional_gaussian [FiniteDimensional ℝ K] [InnerProductSpace ℝ K]
    [SMulCommClass ℝ K K] (p beta : ℝ) (hp : 2 < p) (hdim : Module.finrank ℝ K ≤ 2)
    (phase : Q → K) (hphase : ∀ a, ‖phase a‖=1) (τ : Equiv.Perm Q)
    (hτ : ∀ a, phase (τ a) = -phase a) (phaseOK : K → Prop) (hOK : ∀ a, phaseOK (phase a))
    (hTail : ListTailControl p phase) (hGauss : RowGaussianControl p beta phase) :
    SamplingApproximation p beta phaseOK := by
  classical
  intro δ hδ hδ1
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨H,C,hH,hC,htail⟩ := hTail
  obtain ⟨H₀,hH₀,hgauss⟩ := hGauss (δ/4) (by positivity)
  obtain ⟨m,hm,hm'⟩ := dyadic_truncation_choice p H C H₀ (δ/8) hp hH hC (by positivity)
  let H' := H*((2:ℝ)^m)^(1-rosenthalGamma p)
  have hH' : 0 < H' := hH₀.trans_le hm
  obtain ⟨cG,hcG,hG⟩ := hgauss H' hm
  let A := H^p+2*C
  have hA : 0 ≤ A := by positivity
  let L := p*H'^(p-1)
  have hL : 0 < L := by positivity
  let L₁ := L*(1+A)
  let L₂ := L*(1+1)
  have hL₁ : 0 ≤ L₁ := by positivity
  have hL₂ : 0 ≤ L₂ := by positivity
  let rho := δ/(8*(L₁+L₂+1))
  have hrho : 0 < rho := by positivity
  let t := δ/8
  have ht : 0 < t := by positivity
  let kappa := t^2/(32*L^2)
  have hk : 0 < kappa := by positivity
  obtain ⟨cN,hcN,hcN1,hnet⟩ := geometric_net_budget rho kappa hrho hk
  let cT := δ/(8*(C+1))
  have hcT : 0 < cT := by positivity
  let c := min cN (min cG cT)
  have hc : 0 < c := lt_min hcN (lt_min hcG hcT)
  have hcN' : c ≤ cN := min_le_left _ _
  have hcG' : c ≤ cG := (min_le_right _ _).trans (min_le_left _ _)
  have hcT' : c ≤ cT := (min_le_right _ _).trans (min_le_right _ _)
  have hc1 : c ≤ 1 := hcN'.trans hcN1
  refine ⟨c,hc,hc1,?_⟩
  intro J M l hM hl hd hmono hbudget
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  choose q hq using fun j => balanced_projection M (l j) (hd j)
  by_cases hJ : J = 0
  · subst J
    refine ⟨⟨q,fun s j => Fin.elim0 j,hq⟩,?_,?_⟩
    · intro s j; exact Fin.elim0 j
    · intro g hV hP
      simp [sampleMoment,sampleValue,listMoment,Real.zero_rpow (by linarith : p ≠ 0),
        Real.zero_rpow (by linarith : p/2 ≠ 0)]
      exact hδ.le
  have hdimpos : 0 < ∑ j, l j := by
    let j : Fin J := ⟨0,Nat.pos_of_ne_zero hJ⟩
    exact (hl j).trans_le (single_le_sum (fun i _ => Nat.zero_le _) (mem_univ j))
  obtain ⟨E,hE,hEgood⟩ := htail M J hM l hl hd hmono (hbudget.trans hc1) q hq
  let s₀ : Fin M := ⟨0,hM⟩
  let F := fun (ω : RowSample (Fin J) (Fin M) Q) g =>
    rowAverage (truncatedNormPower p H') (listSampleRows q phase ω g)
  let G := fun g => rowAverage (truncatedNormPower p H') (fun ω : RowSample (Fin J) (Fin M) Q =>
    listSampleRows q phase ω g s₀)
  have hF : ∀ ω ∉ E, ∀ g h, |F ω g-F ω h| ≤ L₁*listGauge p (g-h) := by
    intro ω hω
    apply listGauge_truncated_lipschitz p H' p A hp1 hp1 hH' hl (listSampleRows q phase ω)
      (listSampleRows_smul q phase ω) (listSampleRows_sub q phase ω)
    intro g hg
    have ⟨hP,hV⟩ := (listGauge_le_one_iff p (by linarith) g).mp hg
    have hh := hEgood ω hω g hV 0
    simp only [pow_zero,Real.one_rpow,mul_one] at hh
    have hmoment := moment_le_tail_add p H (by linarith) hH.le (listSampleRows q phase ω g)
    exact hmoment.trans (by dsimp [A]; nlinarith [mul_le_mul_of_nonneg_left hP hC])
  have hG' : ∀ g h, |G g-G h| ≤ L₂*listGauge p (g-h) := by
    apply listGauge_truncated_lipschitz p H' 2 1 hp1 (by norm_num) hH' hl
      (fun g ω => listSampleRows q phase ω g s₀)
      (fun a g ω => listSampleRows_smul q phase ω a g s₀)
      (fun g h ω => listSampleRows_sub q phase ω g h s₀)
    intro g hg
    rw [listSampleRows_variance hM hl hd q hq phase hphase τ hτ g s₀]
    exact ((listGauge_le_one_iff p (by linarith) g).mp hg).2
  have hpoint : ∀ g, listGauge p g ≤ 1 →
      RosUnion.mass (univ.filter fun ω => t < |F ω g-G g|) ≤ 2*Real.exp (-kappa*M) := by
    intro g hg
    refine (mass_mono (B := univ.filter fun ω => t ≤ |F ω g-G g|) ?_).trans ?_
    · intro ω hω
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hω).2.le⟩
    have hconc := listSampleRows_concentration hM hl hd q hq phase hphase g
      ((listGauge_le_one_iff p (by linarith) g).mp hg).2 p H' t hp1 hH' ht s₀
    convert hconc using 2 <;> try rfl
    congr 1
    dsimp [kappa,L]
    ring
  have hlength := length_sum_from_small_budget p hp M J hM l hl hd c hbudget
  have hlength' := hlength.trans (mul_le_mul_of_nonneg_right hcN' (Nat.cast_nonneg M))
  obtain ⟨ω,hω,happrox⟩ := listGauge_net_selection p rho t L₁ L₂ (2*Real.exp (-kappa*M))
    hp1 hrho hL₁ hL₂ (by positivity) hl hdim (hnet M _ hdimpos hlength') E hE F G hF hG' hpoint
  refine ⟨⟨fun j s => q j (ω.1 j s),fun s j => phase (ω.2 (j,s)),
    fun j a => balanced_perm (q j) (hq j) (ω.1 j) a⟩,fun s j => hOK _,?_⟩
  intro g hV hP
  have hunit : listGauge p g ≤ 1 := (listGauge_le_one_iff p (by linarith) g).mpr
    ⟨hP.trans hc1,hV⟩
  have htr := truncation_error p H' (by linarith) hH'.le (listSampleRows q phase ω g)
  have htail' := hEgood ω hω g hV m
  have htailbound : tailMoment p H' (fun s => ‖listSampleRows q phase ω g s‖) ≤ δ/4 := by
    refine htail'.trans ?_
    have hP' := (hP.trans hcT')
    have hCP : C*listMoment p g ≤ δ/8 := by
      refine (mul_le_mul_of_nonneg_left hP' hC).trans ?_
      dsimp [cT]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0 < 8*(C+1) by positivity)).mpr
      nlinarith
    nlinarith only [hCP,hm']
  have hgauss' := hG (fun j x => g j (q j x)) s₀ (listMoment 2 g) (listMoment p g)
      (by simpa [Fintype.card_fin] using (balanced_listMoment hM hl hd q hq g 2).symm)
      (by simpa [Fintype.card_fin] using (balanced_listMoment hM hl hd q hq g p).symm)
      hV (hP.trans hcG')
  have hGbound : |G g-beta*(listMoment 2 g)^(p/2)| ≤ δ/4 := hgauss'
  have hnetbound : |F ω g-G g| ≤ δ/4 := by
    refine (happrox g hunit).trans ?_
    have hh : (L₁+L₂)*rho ≤ δ/8 := by
      dsimp [rho]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0 < 8*(L₁+L₂+1) by positivity)).mpr
      nlinarith
    dsimp [t]
    linarith
  simp only [sampleMoment,sampleValue] 
  have hmoment_eq : (∑ s : Fin M, ‖listSampleRows q phase ω g s‖^p)/(M:ℝ) =
      moment p (fun s => ‖listSampleRows q phase ω g s‖) := by
    unfold moment
    rw [Fintype.card_fin]
  change |(∑ s : Fin M, ‖listSampleRows q phase ω g s‖^p)/(M:ℝ)-beta*(listMoment 2 g)^(p/2)| ≤ δ
  rw [hmoment_eq]
  have htri1 := abs_sub_le (moment p (fun s => ‖listSampleRows q phase ω g s‖)) (F ω g) (G g)
  have htri2 := abs_sub_le (moment p (fun s => ‖listSampleRows q phase ω g s‖)) (G g) (beta*(listMoment 2 g)^(p/2))
  have htr' : |moment p (fun s => ‖listSampleRows q phase ω g s‖)-F ω g| ≤ δ/4 := by
    rw [abs_of_nonneg htr.1]
    exact htr.2.trans htailbound
  linarith

#print axioms sampling_conditional_gaussian
end
end RosWeighted
