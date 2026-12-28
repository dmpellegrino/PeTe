import RosWeightedGeomSharpMin
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1≤p)]

/-- The lower Euclidean section estimate needed for the geometric corollary. -/
def GeomSectionLower : Prop :=
  ∃ a : ℝ, 0<a ∧ ∀ (n:ℕ), 0<n → ∀ w : Fin n→ℝ,
    (∀i,0≤w i) → (∀i,w i≤1) → a*geomR p w ≤ (sectionDim p w : ℝ)

/-- Both comparisons in the geometric corollary, at the attained minimum
embedding dimension. -/
def GeomCorollaryBounds : Prop :=
  ∃ a C L U : ℝ, 0<a ∧ 0<C ∧ 0<L ∧ 0<U ∧
    ∀ (n : ℕ), 0<n → ∀ w : Fin n→ℝ,
      (∀ i, 0≤w i) → (∀ i, w i≤1) → Antitone w →
      a*geomR p w ≤ (sectionDim p w : ℝ) ∧
      (sectionDim p w : ℝ) ≤ C*geomR p w ∧
      ∃ N : ℕ, minDimX p ℝ w 2=(N:WithTop ℕ) ∧ Fits p (K:=ℝ) w 2 N ∧
        (sectionDim p w : ℝ)^(p.toReal/2) ≤ L*N ∧
        (N:ℝ) ≤ U*min ((n:ℝ)^(p.toReal/2)) ((sectionDim p w : ℝ)^(p.toReal^2/(p.toReal+2)))

/-- Sharp example with actual largest section of the prescribed order. -/
def GeomSectionSharpAt (n : ℕ) (R target a C L U : ℝ) : Prop :=
  ∃ (w : Fin n→ℝ) (N : ℕ), (∀ i,0≤w i) ∧ (∀ i,w i≤1) ∧ Antitone w ∧
    a*R≤(sectionDim p w : ℝ) ∧ (sectionDim p w : ℝ)≤C*R ∧
    minDimX p ℝ w 2=(N:WithTop ℕ) ∧ Fits p (K:=ℝ) w 2 N ∧
    target≤L*N ∧ (N:ℝ)≤U*target

def GeomCorollarySharp : Prop :=
  ∃ a C L U : ℝ, 0<a ∧ 0<C ∧ 0<L ∧ 0<U ∧
    ∀ (n : ℕ), 0<n → ∀ R : ℝ,
      (n:ℝ)^(2/p.toReal)≤R → R≤n →
      GeomSectionSharpAt p n R (R^(p.toReal/2)) a C L U ∧
      GeomSectionSharpAt p n R (min ((n:ℝ)^(p.toReal/2)) (R^(p.toReal^2/(p.toReal+2)))) a C L U

theorem geom_corollary_bounds (hp : 2<p.toReal) (hlower : GeomSectionLower p) :
    GeomCorollaryBounds p := by
  obtain ⟨a,ha,hl⟩ := hlower
  obtain ⟨C,hC,hu⟩ := sectionDim_upper p hp
  obtain ⟨L,B,hL,hB,hM⟩ := geom_m2_bound p hp
  let e := p.toReal^2/(p.toReal+2)
  let b := max 1 ((1/a)^e)
  have hb1 : 1≤b := le_max_left _ _
  have hb0 : 0<b := by linarith
  have he : 0≤e := div_nonneg (sq_nonneg _) (by linarith)
  refine ⟨a,C,L,B*b,ha,hC,hL,mul_pos hB hb0,?_⟩
  intro n hn w hw hw1 hm
  have hlow := hl n hn w hw hw1
  have hu' : (sectionDim p w:ℝ)≤C*geomR p w := hu n w
  refine ⟨hlow,hu',?_⟩
  obtain ⟨N,hN,hfit,hlo,hup⟩ := hM n hn w hw hw1 hm
  refine ⟨N,hN,hfit,hlo,?_⟩
  let k := (sectionDim p w:ℝ)
  let A := (n:ℝ)^(p.toReal/2)
  have hR0 : 0≤geomR p w := by linarith [(geomR_conditions p hp hn w).1]
  have hk0 : 0≤k := Nat.cast_nonneg _
  have hRk : geomR p w ≤ (1/a)*k := by
    rw [one_div,← div_eq_inv_mul]
    exact (le_div_iff₀ ha).2 (by simpa [mul_comm] using hlow)
  have hPow := Real.rpow_le_rpow hR0 hRk he
  rw [Real.mul_rpow (by positivity : 0≤1/a) hk0] at hPow
  have hPow' : (geomR p w)^e≤b*k^e :=
    hPow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hk0 _))
  have hAm : A≤b*A := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb1 (Real.rpow_nonneg (Nat.cast_nonneg n) (p.toReal/2))
  have hMin : min A ((geomR p w)^e)≤ b*min A (k^e) := by
    rw [mul_min_of_nonneg _ _ hb0.le]
    exact min_le_min hAm hPow'
  change (N:ℝ)≤B*b*min A (k^e)
  rw [mul_assoc]
  exact hup.trans (mul_le_mul_of_nonneg_left hMin hB.le)

theorem geom_corollary_sharp (hp : 2<p.toReal) (hlower : GeomSectionLower p) :
    GeomCorollarySharp p := by
  obtain ⟨a,ha,hl⟩ := hlower
  obtain ⟨C,hC,hu⟩ := sectionDim_upper p hp
  obtain ⟨L,U,hL,hU,hM⟩ := geomSharp_minimum p hp
  refine ⟨a,3*C,L,U,ha,by positivity,hL,hU,?_⟩
  intro n hn R hR hRn
  have htransfer (target : ℝ) (h : GeomSharpAt p n R target L U) :
      GeomSectionSharpAt p n R target a (3*C) L U := by
    obtain ⟨w,N,hw,hw1,hm,hRg,hgR,hN,hfit,hlo,hup⟩ := h
    have hlow := hl n hn w hw hw1
    have hu' : (sectionDim p w:ℝ)≤C*geomR p w := hu n w
    exact ⟨w,N,hw,hw1,hm,(mul_le_mul_of_nonneg_left hRg ha.le).trans hlow,
      hu'.trans ((mul_le_mul_of_nonneg_left hgR hC.le).trans_eq (by ring)),hN,hfit,hlo,hup⟩
  obtain ⟨h₁,h₂⟩ := hM n hn R hR hRn
  exact ⟨htransfer _ h₁,htransfer _ h₂⟩

theorem RosenthalV48GeomCorollary_conditional (hp : 2<p.toReal) (hlower : GeomSectionLower p) :
    GeomCorollaryBounds p ∧ GeomCorollarySharp p :=
  ⟨geom_corollary_bounds p hp hlower,geom_corollary_sharp p hp hlower⟩

#print axioms RosenthalV48GeomCorollary_conditional
end
end RosWeighted
