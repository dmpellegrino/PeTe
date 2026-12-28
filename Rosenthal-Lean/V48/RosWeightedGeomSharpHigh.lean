import RosWeightedGeomSharpScales
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

theorem geomSharp_high (p : ℝ≥0∞) [Fact (1≤p)] (hp : 2<p.toReal) (n : ℕ) (hn : 0<n)
    (R : ℝ) (hR : (n:ℝ)^(2/p.toReal)≤R) (hRn : R≤n) :
    ∃ w : Fin n→ℝ,
      (∀ i, 0≤w i) ∧ (∀ i, w i≤1) ∧ Antitone w ∧
      (∑ i, (w i)^2)=R ∧
      min ((n:ℝ)^(p.toReal/2)) (R^(p.toReal^2/(p.toReal+2))) ≤
        ((2:ℝ)^(p.toReal))*F p w 1 ∧
      F p w 1≤(2+(2:ℝ)^(p.toReal/2))*min ((n:ℝ)^(p.toReal/2)) (R^(p.toReal^2/(p.toReal+2))) := by
  let r := p.toReal
  have hr : 2<r := hp
  let b := 2*r/(r+2)
  let e := r^2/(r+2)
  let l := min n ⌈R^b⌉₊
  obtain ⟨hR1,hnR⟩ := geomSharp_base r R hr n hn hR
  obtain ⟨hRl,hlR,hmin,hln⟩ := geomSharp_support r R hr hR1 n hRn
  change min (n:ℝ) (R^b)≤(l:ℝ) at hmin
  change (l:ℝ)≤2*R^b at hlR
  have hR0 : 0<R := by linarith
  have hl0 : 0<(l:ℝ) := hR0.trans_le hRl
  let a := Real.sqrt (R/(l:ℝ))
  have ha0 : 0≤a := Real.sqrt_nonneg _
  have ha2 : a^2=R/(l:ℝ) := Real.sq_sqrt (div_nonneg hR0.le hl0.le)
  have ha1 : a≤1 := by
    have hh := (div_le_one hl0).mpr hRl
    change R/(l:ℝ)≤1 at hh
    nlinarith
  let w := geomStep n l a
  have hw := geomStep_nonneg n l a ha0
  have hw1 := geomStep_le_one n l a ha1
  have hm := geomStep_antitone n l a ha0
  have hmass : (∑ i,(w i)^2)=R := by
    rw [geomStep_mass n l hln a,ha2]
    field_simp
  refine ⟨w,hw,hw1,hm,hmass,?_,?_⟩
  · let Z := min ((n:ℝ)^(r/2)) (R^e)
    have he : b*(r/2)=e := by unfold b e; field_simp [show r+2≠0 by linarith]; ring
    have heb : e+b=r := by unfold e b; field_simp [show r+2≠0 by linarith]; ring
    have hhead : Z≤(l:ℝ)^(r/2) := by
      rcases le_total (n:ℝ) (R^b) with hn|hn
      · have hnl : (n:ℝ)≤l := by simpa only [min_eq_left hn] using hmin
        have hh := Real.rpow_le_rpow (Nat.cast_nonneg n) hnl (show 0≤r/2 by linarith)
        exact (min_le_left _ _).trans hh
      · have hnl : R^b≤(l:ℝ) := by simpa only [min_eq_right hn] using hmin
        have hh := Real.rpow_le_rpow (Real.rpow_nonneg hR0.le _) hnl (show 0≤r/2 by linarith)
        rw [← Real.rpow_mul hR0.le,he] at hh
        exact (min_le_right _ _).trans hh
    have htailEq : (l:ℝ)^(r-1)*a^(2*r)=R^r/l := by
      rw [show a^(2*r)=(a^2)^r by rw [← Real.rpow_two,← Real.rpow_mul ha0],ha2,
        Real.div_rpow hR0.le hl0.le]
      rw [show (l:ℝ)^(r-1)*(R^r/(l:ℝ)^r)=R^r*((l:ℝ)^(r-1)/(l:ℝ)^r) by ring,
        ← Real.rpow_sub hl0,show r-1-r=(-1:ℝ) by ring,Real.rpow_neg_one,← div_eq_mul_inv]
    have htail : Z/2 ≤ R^r/l := by
      apply (le_div_iff₀ hl0).mpr
      have hZ : Z≤R^e := min_le_right _ _
      have hZ0 : 0≤Z := le_min (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.rpow_nonneg hR0.le _)
      have hh := mul_le_mul_of_nonneg_left hlR (show 0≤Z/2 by positivity)
      have hh' := mul_le_mul_of_nonneg_right hZ (Real.rpow_nonneg hR0.le b)
      have heq : R^e*R^b=R^r := by rw [← Real.rpow_add hR0,heb]
      nlinarith only [hh,hh',heq]
    have hZ0 : 0≤Z := le_min (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.rpow_nonneg hR0.le _)
    have hhalf : Z/2≤min ((l:ℝ)^(r/2)) ((l:ℝ)^(r-1)*a^(2*r)) := by
      rw [htailEq]
      exact le_min (by linarith) htail
    have hh := geomStep_F_lower p hp hln a 1 ha0 (by norm_num)
    simp only [Real.one_rpow,div_one] at hh
    change (l:ℝ)+min ((l:ℝ)^(r/2)) ((l:ℝ)^(r-1)*a^(2*r)) ≤ (2:ℝ)^(r-1)*F p w 1 at hh
    have hfin : Z/2≤(2:ℝ)^(r-1)*F p w 1 :=
      hhalf.trans ((le_add_of_nonneg_left (Nat.cast_nonneg l)).trans hh)
    change Z≤(2:ℝ)^r*F p w 1
    rw [show r=(r-1)+1 by ring,Real.rpow_add (by norm_num : 0<(2:ℝ)),Real.rpow_one]
    linarith
  · exact F_geom_min p hp w hw hm R hR1 hmass.le hnR hn

#print axioms geomSharp_high
end
end RosWeighted
