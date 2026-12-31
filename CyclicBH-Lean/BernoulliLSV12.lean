import CyclicBH_V11
import BernoulliConstantV12
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace CyclicBH
open Set Filter Topology

/-- Comparison on a positive interval from a pointwise differentiable formula. -/
private lemma lsSlope {f g : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt f (g x) x)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ t ∈ Ioo x y, g t = (f y-f x)/(y-x) := by
  apply exists_hasDerivAt_eq_slope f g hxy
  · intro t ht
    exact (h t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  · intro t ht
    exact h t (hx.trans ht.1)

private lemma lsMono {f g : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt f (g x) x)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hs : ∀ t ∈ Ioo x y, 0 ≤ g t) : f x ≤ f y := by
  rcases hxy.eq_or_lt with he | hlt
  · rw [he]
  · obtain ⟨t,ht,he⟩ := lsSlope h hx hlt
    have hh := hs t ht
    rw [he] at hh
    exact sub_nonneg.mp (by simpa using (le_div_iff₀ (sub_pos.mpr hlt)).1 hh)

private lemma lsAnti {f g : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt f (g x) x)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hs : ∀ t ∈ Ioo x y, g t ≤ 0) : f y ≤ f x := by
  rcases hxy.eq_or_lt with he | hlt
  · rw [he]
  · obtain ⟨t,ht,he⟩ := lsSlope h hx hlt
    have hh := hs t ht
    rw [he] at hh
    exact sub_nonpos.mp (by simpa using (div_le_iff₀ (sub_pos.mpr hlt)).1 hh)

/-- A twice differentiable function with two double zeros and a second
derivative that first strictly decreases and then strictly increases is nonnegative. -/
theorem bernoulliDoubleWell (f g h : ℝ → ℝ) (a b c : ℝ)
    (ha : 0 < a) (hab : a < b) (_hc : 0 < c)
    (hf : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (hg : ∀ x, 0 < x → HasDerivAt g (h x) x)
    (hanti : StrictAntiOn h (Ioc 0 c))
    (hmono : StrictMonoOn h (Ici c))
    (hfa : f a = 0) (hfb : f b = 0) (hga : g a = 0) (hgb : g b = 0)
    (x : ℝ) (hx : 0 < x) : 0 ≤ f x := by
  obtain ⟨z,hz,hgz⟩ := lsSlope hf ha hab
  rw [hfa,hfb,sub_self,zero_div] at hgz
  obtain ⟨u,hu,hhu⟩ := lsSlope hg ha hz.1
  rw [hga,hgz,sub_self,zero_div] at hhu
  obtain ⟨v,hv,hhv⟩ := lsSlope hg (ha.trans hz.1) hz.2
  rw [hgz,hgb,sub_self,zero_div] at hhv
  have huv : u < v := hu.2.trans hv.1
  have hu0 : 0 < u := ha.trans hu.1
  have huc : u < c := by
    by_contra! hn
    have hh := hmono hn (hn.trans huv.le) huv
    rw [hhu,hhv] at hh
    linarith
  have hcv : c < v := by
    by_contra! hn
    have hh := hanti ⟨hu0,huv.le.trans hn⟩ ⟨hu0.trans huv,hn⟩ huv
    rw [hhu,hhv] at hh
    linarith
  have hleft (t : ℝ) (ht : 0 < t) (htu : t ≤ u) : 0 ≤ h t := by
    have hh := hanti.antitoneOn ⟨ht,htu.trans huc.le⟩ ⟨hu0,huc.le⟩ htu
    rw [hhu] at hh
    exact hh
  have hright (t : ℝ) (hvt : v ≤ t) : 0 ≤ h t := by
    have hh := hmono.monotoneOn hcv.le (hcv.le.trans hvt) hvt
    rw [hhv] at hh
    exact hh
  have hmid (t : ℝ) (hut : u ≤ t) (htv : t ≤ v) : h t ≤ 0 := by
    by_cases ht : t ≤ c
    · have hh := hanti.antitoneOn ⟨hu0,huc.le⟩ ⟨hu0.trans_le hut,ht⟩ hut
      rw [hhu] at hh
      exact hh
    · have hh := hmono.monotoneOn (le_of_not_ge ht) hcv.le htv
      rw [hhv] at hh
      exact hh
  have gl (t : ℝ) (ht : 0 < t) (hta : t ≤ a) : g t ≤ 0 := by
    rw [← hga]
    exact lsMono hg ht hta (fun p hp => hleft p (ht.trans hp.1) (hp.2.le.trans hu.1.le))
  have gm1 (t : ℝ) (hat : a ≤ t) (htz : t ≤ z) : 0 ≤ g t := by
    by_cases htu : t ≤ u
    · rw [← hga]
      exact lsMono hg ha hat (fun p hp => hleft p (ha.trans hp.1) (hp.2.le.trans htu))
    · rw [← hgz]
      exact lsAnti hg (ha.trans_le hat) htz (fun p hp => hmid p ((le_of_not_ge htu).trans hp.1.le)
        (hp.2.le.trans hv.1.le))
  have gm2 (t : ℝ) (hzt : z ≤ t) (htb : t ≤ b) : g t ≤ 0 := by
    by_cases htv : t ≤ v
    · rw [← hgz]
      exact lsAnti hg (ha.trans hz.1) hzt (fun p hp => hmid p (hu.2.le.trans hp.1.le)
        (hp.2.le.trans htv))
    · rw [← hgb]
      exact lsMono hg ((ha.trans hz.1).trans_le hzt) htb (fun p hp => hright p
        ((le_of_not_ge htv).trans hp.1.le))
  have gr (t : ℝ) (hbt : b ≤ t) : 0 ≤ g t := by
    rw [← hgb]
    exact lsMono hg (ha.trans hab) hbt (fun p hp => hright p (hv.2.le.trans hp.1.le))
  by_cases hxa : x ≤ a
  · rw [← hfa]
    exact lsAnti hf hx hxa (fun p hp => gl p (hx.trans hp.1) hp.2.le)
  by_cases hxz : x ≤ z
  · rw [← hfa]
    exact lsMono hf ha (le_of_not_ge hxa) (fun p hp => gm1 p hp.1.le (hp.2.le.trans hxz))
  by_cases hxb : x ≤ b
  · rw [← hfb]
    exact lsAnti hf hx hxb (fun p hp => gm2 p ((le_of_not_ge hxz).trans hp.1.le) hp.2.le)
  · rw [← hfb]
    exact lsMono hf (ha.trans hab) (le_of_not_ge hxb) (fun p hp => gr p hp.1.le)

noncomputable def bernoulliEntropy (r a b : ℝ) : ℝ :=
  r*a^2*Real.log (a^2) + (1-r)*b^2*Real.log (b^2) -
    (r*a^2+(1-r)*b^2)*Real.log (r*a^2+(1-r)*b^2)

private noncomputable def lsQ (r x : ℝ) := r*x^2+(1-r)
private noncomputable def lsGap (r C x : ℝ) :=
  C*r*(1-r)*(x-1)^2 - (r*x^2*Real.log (x^2) - lsQ r x * Real.log (lsQ r x))
private noncomputable def lsG1 (r C x : ℝ) :=
  2*C*r*(1-r)*(x-1) - 2*r*x*(Real.log (x^2)-Real.log (lsQ r x))
private noncomputable def lsG2 (r C x : ℝ) :=
  2*C*r*(1-r) - 2*r*(Real.log (x^2)-Real.log (lsQ r x)) - 4*r*(1-r)/(lsQ r x)
private noncomputable def lsG3 (r x : ℝ) :=
  4*r*(1-r)*(r*x^2-(1-r))/(x*(lsQ r x)^2)

private lemma lsQpos {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (x : ℝ) :
    0 < lsQ r x := by unfold lsQ; positivity

private lemma lsQderiv (r x : ℝ) : HasDerivAt (lsQ r) (2*r*x) x := by
  have h := ((hasDerivAt_id x).pow 2).const_mul r
  apply (h.add_const (1-r)).congr_deriv
  simp
  ring

private lemma lsGap_deriv (r C x : ℝ) (hr : 0 < r) (hr1 : r < 1) (hx : 0 < x) :
    HasDerivAt (lsGap r C) (lsG1 r C x) x := by
  have hq := lsQderiv r x
  have hq0 := (lsQpos hr hr1 x).ne'
  have hx2 := (hasDerivAt_id x).pow 2
  have hlog := hx2.log (pow_ne_zero 2 hx.ne')
  have hqlog := hq.log hq0
  have hA := (((hasDerivAt_id x).sub_const 1).pow 2).const_mul (C*r*(1-r))
  have hB := (hx2.const_mul r).mul hlog
  have hD := hq.mul hqlog
  have h := hA.sub (hB.sub hD)
  apply h.congr_deriv
  unfold lsG1
  simp
  field_simp
  ring

private lemma lsG1_deriv (r C x : ℝ) (hr : 0 < r) (hr1 : r < 1) (hx : 0 < x) :
    HasDerivAt (lsG1 r C) (lsG2 r C x) x := by
  have hq := lsQderiv r x
  have hq0 := (lsQpos hr hr1 x).ne'
  have hx2 := (hasDerivAt_id x).pow 2
  have hlog := hx2.log (pow_ne_zero 2 hx.ne')
  have hqlog := hq.log hq0
  have hA := ((hasDerivAt_id x).sub_const 1).const_mul (2*C*r*(1-r))
  have hB := ((hasDerivAt_id x).const_mul (2*r)).mul (hlog.sub hqlog)
  have h := hA.sub hB
  apply h.congr_deriv
  unfold lsG2
  simp
  field_simp
  unfold lsQ
  ring

private lemma lsG2_deriv (r C x : ℝ) (hr : 0 < r) (hr1 : r < 1) (hx : 0 < x) :
    HasDerivAt (lsG2 r C) (lsG3 r x) x := by
  have hq := lsQderiv r x
  have hq0 := (lsQpos hr hr1 x).ne'
  have hx2 := (hasDerivAt_id x).pow 2
  have hlog := hx2.log (pow_ne_zero 2 hx.ne')
  have hqlog := hq.log hq0
  have hA := (hlog.sub hqlog).const_mul (2*r)
  have hB := (hasDerivAt_const x (4*r*(1-r))).div hq hq0
  have h := ((hasDerivAt_const x (2*C*r*(1-r))).sub hA).sub hB
  apply h.congr_deriv
  unfold lsG3
  simp
  field_simp
  unfold lsQ
  ring


private lemma lsG2_shape (r C : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    StrictAntiOn (lsG2 r C) (Ioc 0 (Real.sqrt ((1-r)/r))) ∧
    StrictMonoOn (lsG2 r C) (Ici (Real.sqrt ((1-r)/r))) := by
  let c := Real.sqrt ((1-r)/r)
  have hc : 0 < c := by unfold c; exact Real.sqrt_pos.2 (by positivity)
  have hcs : c^2 = (1-r)/r := by unfold c; exact Real.sq_sqrt (by positivity)
  have hmul : r*c^2 = 1-r := by rw [hcs]; field_simp
  constructor
  · intro x hx y hy hxy
    obtain ⟨t,ht,he⟩ := lsSlope (lsG2_deriv r C · hr hr1 ·) hx.1 hxy
    have ht0 := hx.1.trans ht.1
    have htc := ht.2.trans_le hy.2
    have hs : t^2 < c^2 := by nlinarith only [mul_pos (sub_pos.mpr htc) (by positivity : 0 < c+t)]
    have hnum : r*t^2-(1-r) < 0 := by
      have hh := mul_lt_mul_of_pos_left hs hr
      linarith
    have htneg : lsG3 r t < 0 := by
      unfold lsG3
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hnum)
        (mul_pos ht0 (sq_pos_of_ne_zero (lsQpos hr hr1 t).ne'))
    rw [he] at htneg
    exact sub_neg.mp (by simpa using (div_lt_iff₀ (sub_pos.mpr hxy)).1 htneg)
  · intro x hx y hy hxy
    obtain ⟨t,ht,he⟩ := lsSlope (lsG2_deriv r C · hr hr1 ·) (hc.trans_le hx) hxy
    have hct := hx.trans_lt ht.1
    have ht0 := hc.trans hct
    have hs : c^2 < t^2 := by nlinarith only [mul_pos (sub_pos.mpr hct) (by positivity : 0 < c+t)]
    have hnum : 0 < r*t^2-(1-r) := by
      have hh := mul_lt_mul_of_pos_left hs hr
      linarith
    have htpos : 0 < lsG3 r t := by
      unfold lsG3
      exact div_pos (mul_pos (by positivity) hnum)
        (mul_pos ht0 (sq_pos_of_ne_zero (lsQpos hr hr1 t).ne'))
    rw [he] at htpos
    exact sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr hxy)).1 htpos)

private lemma lsGap_one (r C : ℝ) : lsGap r C 1 = 0 := by
  have hq : lsQ r 1 = 1 := by unfold lsQ; ring
  simp [lsGap,hq]

private lemma lsG1_one (r C : ℝ) : lsG1 r C 1 = 0 := by
  have hq : lsQ r 1 = 1 := by unfold lsQ; ring
  simp [lsG1,hq]

private lemma lsGap_other_zero (r : ℝ) (hr : 0 < r) (hrh : r < 1/2) :
    lsGap r (bernoulliLSConstant r) ((1-r)/r) = 0 ∧
    lsG1 r (bernoulliLSConstant r) ((1-r)/r) = 0 := by
  let t := (1-r)/r
  have hQ : lsQ r t = t := by unfold lsQ t; field_simp; ring
  have hC : bernoulliLSConstant r = Real.log t/(1-2*r) := by
    unfold bernoulliLSConstant t
    rw [if_neg (by linarith : r ≠ 1/2)]
  have hden : 0 < 1-2*r := by linarith
  change lsGap r (bernoulliLSConstant r) t = 0 ∧ lsG1 r (bernoulliLSConstant r) t = 0
  rw [hC]
  constructor
  · unfold lsGap
    rw [hQ, Real.log_pow]
    norm_num
    change Real.log t/(1-2*r)*r*(1-r)*(t-1)^2 -
      (r*t^2*(2*Real.log t)- t*Real.log t) = 0
    generalize Real.log t = L
    have he : t = (1-r)/r := rfl
    rw [he]
    field_simp [hr.ne', hden.ne']
    ring
  · unfold lsG1
    rw [hQ, Real.log_pow]
    norm_num
    change 2*(Real.log t/(1-2*r))*r*(1-r)*(t-1) -
      2*r*t*(2*Real.log t-Real.log t) = 0
    generalize Real.log t = L
    have he : t = (1-r)/r := rfl
    rw [he]
    field_simp [hr.ne', hden.ne']
    ring

private theorem lsGap_nonnegative_pos (r x : ℝ) (hr : 0 < r) (hrh : r ≤ 1/2) (hx : 0 < x) :
    0 ≤ lsGap r (bernoulliLSConstant r) x := by
  let C := bernoulliLSConstant r
  have hr1 : r < 1 := by linarith
  obtain ⟨han,hmo⟩ := lsG2_shape r C hr hr1
  by_cases hh : r = 1/2
  · subst r
    have hC : C = 2 := by simp [C,bernoulliLSConstant]
    have hc : Real.sqrt ((1-(1/2:ℝ))/(1/2)) = 1 := by norm_num
    rw [hc] at han hmo
    have hzero : lsG2 (1/2) C 1 = 0 := by
      unfold lsG2 lsQ
      rw [hC]
      norm_num
    have hnon (t : ℝ) (ht : 0 < t) : 0 ≤ lsG2 (1/2) C t := by
      rw [← hzero]
      by_cases ht1 : t ≤ 1
      · exact han.antitoneOn ⟨ht,ht1⟩ ⟨zero_lt_one,le_rfl⟩ ht1
      · exact hmo.monotoneOn (Set.mem_Ici.mpr (le_refl (1:ℝ))) (le_of_not_ge ht1) (le_of_not_ge ht1)
    change 0 ≤ lsGap (1/2) C x
    rw [← lsGap_one (1/2) C]
    by_cases hx1 : x ≤ 1
    · apply lsAnti (lsGap_deriv (1/2) C · (by norm_num) (by norm_num) ·) hx hx1
      intro t ht
      rw [← lsG1_one (1/2) C]
      exact lsMono (lsG1_deriv (1/2) C · (by norm_num) (by norm_num) ·)
        (hx.trans ht.1) ht.2.le (fun u hu => hnon u (hx.trans (ht.1.trans hu.1)))
    · refine lsMono (lsGap_deriv (1/2) C · (by norm_num) (by norm_num) ·) zero_lt_one (le_of_not_ge hx1) ?_
      intro t ht
      rw [← lsG1_one (1/2) C]
      exact lsMono (lsG1_deriv (1/2) C · (by norm_num) (by norm_num) ·)
        zero_lt_one ht.1.le (fun u hu => hnon u (zero_lt_one.trans hu.1))
  · have hrh' : r < 1/2 := lt_of_le_of_ne hrh hh
    obtain ⟨hF,hG⟩ := lsGap_other_zero r hr hrh'
    have ht : 1 < (1-r)/r := (lt_div_iff₀ hr).mpr (by linarith)
    have hc : 0 < Real.sqrt ((1-r)/r) := Real.sqrt_pos.2 (by positivity)
    exact bernoulliDoubleWell (lsGap r C) (lsG1 r C) (lsG2 r C)
      1 ((1-r)/r) (Real.sqrt ((1-r)/r)) zero_lt_one ht hc
      (lsGap_deriv r C · hr hr1 ·) (lsG1_deriv r C · hr hr1 ·) han hmo
      (lsGap_one r C) hF (lsG1_one r C) hG x hx


private lemma lsEntropy_scale (r t b : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (ht : 0 < t) (hb : 0 < b) :
    bernoulliEntropy r (b*t) b =
      b^2*(r*t^2*Real.log (t^2)-lsQ r t*Real.log (lsQ r t)) := by
  have hq : 0 < lsQ r t := lsQpos hr hr1 t
  unfold bernoulliEntropy
  rw [show (b*t)^2=b^2*t^2 by ring,
    show r*(b^2*t^2)+(1-r)*b^2 = b^2*lsQ r t by unfold lsQ; ring,
    Real.log_mul (pow_ne_zero 2 hb.ne') (pow_ne_zero 2 ht.ne'),
    Real.log_mul (pow_ne_zero 2 hb.ne') hq.ne']
  generalize Real.log (lsQ r t) = L
  unfold lsQ
  ring

private theorem bernoulliLogSobolev_pos (r a b : ℝ) (hr : 0 < r) (hrh : r ≤ 1/2)
    (ha : 0 < a) (hb : 0 < b) :
    bernoulliEntropy r a b ≤ bernoulliLSConstant r*r*(1-r)*(a-b)^2 := by
  let t := a/b
  have ht : 0 < t := div_pos ha hb
  have ha' : a = b*t := by unfold t; field_simp
  have hh := lsGap_nonnegative_pos r t hr hrh ht
  unfold lsGap at hh
  have he := mul_le_mul_of_nonneg_left (sub_nonneg.mp hh) (sq_nonneg b)
  rw [ha',lsEntropy_scale r t b hr (by linarith) ht hb]
  refine he.trans_eq ?_
  ring

/-- Sharp two-point log-Sobolev inequality on a biased Bernoulli space,
including zero entries by continuity. -/
theorem bernoulliLogSobolev (r a b : ℝ) (hr : 0 < r) (hrh : r ≤ 1/2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bernoulliEntropy r a b ≤ bernoulliLSConstant r*r*(1-r)*(a-b)^2 := by
  let F (t : ℝ) := bernoulliEntropy r (a+t) (b+t)
  have hA : Continuous (fun t : ℝ => (a+t)^2) := by fun_prop
  have hB : Continuous (fun t : ℝ => (b+t)^2) := by fun_prop
  have hQ : Continuous (fun t : ℝ => r*(a+t)^2 + (1-r)*(b+t)^2) := by fun_prop
  have hL := Real.continuous_mul_log.comp hA
  have hR := Real.continuous_mul_log.comp hB
  have hD := Real.continuous_mul_log.comp hQ
  have hF : Continuous F := by
    unfold F bernoulliEntropy
    have h := ((hL.const_mul r).add (hR.const_mul (1-r))).sub hD
    convert h using 1
    funext t
    simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]
    ring
  have hlim : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (bernoulliEntropy r a b)) := by
    have H : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)) :=
      (hF.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [F] using H
  apply le_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
  have hh := bernoulliLogSobolev_pos r (a+t) (b+t) hr hrh (by exact add_pos_of_nonneg_of_pos ha ht)
    (by exact add_pos_of_nonneg_of_pos hb ht)
  unfold F
  have he : a+t-(b+t) = a-b := by ring
  rw [he] at hh
  exact hh


#print axioms CyclicBH.bernoulliDoubleWell
#print axioms CyclicBH.lsGap_deriv
#print axioms CyclicBH.lsG1_deriv
#print axioms CyclicBH.lsG2_deriv
#print axioms CyclicBH.lsGap_nonnegative_pos
#print axioms CyclicBH.bernoulliLogSobolev
end CyclicBH
