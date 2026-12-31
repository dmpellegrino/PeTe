import CyclicBH_V09
import BohrBinomialV10

namespace CyclicBH
open Filter Topology

/-- The leading comparison function from (6.7). -/
noncomputable def bohrScale (q n d : ℕ) : ℝ :=
  (n : ℝ) ^ (1 / (2 * (d : ℝ))) *
    Real.sqrt ((d : ℝ) / (Real.exp 1 * ((q : ℝ)-1) * n))

/-- The analytic comparison step of (6.7), isolating the binomial estimate (6.9). -/
theorem bohrAsymptotic_of_binomial (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => (d n : ℝ) / n) atTop (𝓝 0))
    (hbin : Tendsto (fun n : ℕ => Real.log (n.choose (d n)) / d n -
      Real.log ((n : ℝ) / d n) - 1) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => homogeneousBohrRadius q n (d n) / bohrScale q n (d n))
      atTop (𝓝 1) := by
  let Q : ℝ := (q : ℝ)-1
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : 0 < Q := by unfold Q; linarith
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  let E (n : ℕ) := Real.log (n.choose (d n)) / d n - Real.log ((n : ℝ) / d n) - 1
  let L (n : ℕ) := Real.log (optimalUniformBH q (d n)) / (d n : ℝ)
  let V (n : ℕ) := Real.log 2 + Real.log (Real.log (q : ℝ) + Real.log 8 / n) / 2
  let M (n : ℕ) := Real.log n / (2*(d n : ℝ)) +
    (Real.log (d n) - 1 - Real.log Q - Real.log n)/2
  have hdR : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < d n ∧ d n ≤ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      hd.eventually (eventually_gt_atTop (0 : ℕ)),
      hsmall (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn hd' hs
    have hn' : 0 < (n : ℝ) := by positivity
    have hh : (d n : ℝ) < n := by
      have h := (div_lt_iff₀ hn').mp hs
      simpa using h
    exact ⟨hn, hd', le_of_lt (by exact_mod_cast hh)⟩
  have hL : Tendsto L atTop (𝓝 0) := by
    have ht := ((optimalUniformBH_rootLimit q).comp hd).log one_ne_zero
    rw [Real.log_one] at ht
    apply ht.congr'
    filter_upwards [hevent] with n hn
    have hB : 0 < optimalUniformBH q (d n) := by linarith [(optimalUniformBH_bounds q hn.2.1).1]
    change Real.log (optimalUniformBH q (d n) ^ (1/(d n : ℝ))) = _
    rw [Real.log_rpow hB]
    unfold L
    ring
  have hlogD : Tendsto (fun n : ℕ => Real.log (d n) / (d n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hdR
  have hV : Tendsto V atTop (𝓝 (Real.log 2 + Real.log (Real.log (q : ℝ)) / 2)) := by
    have h := (tendsto_const_nhds.add (hnR.const_div_atTop (Real.log 8)) :
      Tendsto (fun n : ℕ => Real.log (q : ℝ) + Real.log 8 / n) atTop
        (𝓝 (Real.log (q : ℝ) + 0)))
    rw [add_zero] at h
    exact tendsto_const_nhds.add ((h.log hlogq.ne').div_const 2)
  have hE : Tendsto E atTop (𝓝 0) := hbin
  have hC : Tendsto (fun n : ℕ => (1 + E n + Real.log Q)/(d n : ℝ)) atTop (𝓝 0) :=
    ((tendsto_const_nhds.add hE).add tendsto_const_nhds).div_atTop hdR
  let l (n : ℕ) := -L n - E n / 2 +
    (-(Real.log (d n)/(d n : ℝ)) + (1 + E n + Real.log Q)/(d n : ℝ))/2
  let u (n : ℕ) := V n / (d n : ℝ) - E n / 2
  have hl : Tendsto l atTop (𝓝 0) := by
    have ht := (hL.neg.sub (hE.div_const 2)).add ((hlogD.neg.add hC).div_const 2)
    simpa only [l, neg_zero, zero_div, sub_zero, add_zero] using ht
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [zero_div, sub_zero] using (hV.div_atTop hdR).sub (hE.div_const 2)
  have hcalc : ∀ᶠ n : ℕ in atTop,
      l n ≤ Real.log (homogeneousBohrRadius q n (d n)) - M n ∧
      Real.log (homogeneousBohrRadius q n (d n)) - M n ≤ u n := by
    filter_upwards [hevent] with n hn
    obtain ⟨hn,hdn,hdle⟩ := hn
    have hn' : 0 < (n : ℝ) := by positivity
    have hd' : 0 < (d n : ℝ) := by positivity
    have hc : 0 < (n.choose (d n) : ℝ) := by exact_mod_cast Nat.choose_pos hdle
    have hB : 0 < optimalUniformBH q (d n) := by linarith [(optimalUniformBH_bounds q hdn).1]
    have hcst : 0 < (n : ℝ) * Real.log q + Real.log 8 :=
      add_pos (mul_pos hn' hlogq) (Real.log_pos (by norm_num))
    have hVpos : 0 < Real.log (q : ℝ) + Real.log 8 / n :=
      add_pos hlogq (div_pos (Real.log_pos (by norm_num)) hn')
    obtain ⟨hlo,hup⟩ := homogeneousBohrTwoSided q n (d n) hq hdn hdle
    have lowpos : 0 < (optimalUniformBH q (d n)) ^ (-(d n : ℝ)⁻¹) *
      (n.choose (d n) : ℝ) ^ (-((d n : ℝ)-1)/(2*(d n : ℝ)^2)) *
      Q ^ (-((d n : ℝ)-1)/(2*(d n : ℝ))) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hB _) (Real.rpow_pos_of_pos hc _))
        (Real.rpow_pos_of_pos hQ _)
    change _ * _ * Q ^ _ ≤ _ at hlo
    change _ ≤ _ * _ * Q ^ _ at hup
    have hR : 0 < homogeneousBohrRadius q n (d n) := lowpos.trans_le hlo
    have hloglo := Real.log_le_log lowpos hlo
    have hlogup := Real.log_le_log hR hup
    rw [Real.log_mul (mul_ne_zero (Real.rpow_pos_of_pos hB _).ne'
       (Real.rpow_pos_of_pos hc _).ne') (Real.rpow_pos_of_pos hQ _).ne',
       Real.log_mul (Real.rpow_pos_of_pos hB _).ne' (Real.rpow_pos_of_pos hc _).ne',
       Real.log_rpow hB, Real.log_rpow hc, Real.log_rpow hQ] at hloglo
    have h2sqrt : 0 < 2 * Real.sqrt ((n : ℝ) * Real.log q + Real.log 8) := by positivity
    rw [Real.log_mul (mul_ne_zero (Real.rpow_pos_of_pos h2sqrt _).ne'
      (Real.rpow_pos_of_pos hc _).ne') (Real.rpow_pos_of_pos hQ _).ne',
      Real.log_mul (Real.rpow_pos_of_pos h2sqrt _).ne' (Real.rpow_pos_of_pos hc _).ne',
      Real.log_rpow h2sqrt, Real.log_rpow hc, Real.log_rpow hQ,
      Real.log_mul (by norm_num) (Real.sqrt_pos.2 hcst).ne', Real.log_sqrt hcst.le] at hlogup
    have hfact : (n : ℝ) * Real.log q + Real.log 8 =
      (n : ℝ) * (Real.log q + Real.log 8 / n) := by field_simp
    rw [hfact, Real.log_mul hn'.ne' hVpos.ne'] at hlogup
    constructor
    · have hident :
          l n + M n =
            -(d n : ℝ)⁻¹ * Real.log (optimalUniformBH q (d n)) +
            (-((d n : ℝ)-1)/(2*(d n : ℝ)^2)) * Real.log (n.choose (d n)) +
            (-((d n : ℝ)-1)/(2*(d n : ℝ))) * Real.log Q := by
        unfold l M L E
        rw [Real.log_div hn'.ne' hd'.ne']
        field_simp
        ring
      linarith
    · have hident :
          u n + M n =
            (d n : ℝ)⁻¹ * (Real.log 2 +
              (Real.log n + Real.log (Real.log q + Real.log 8 / n))/2) +
            (-1/(2*(d n : ℝ))) * Real.log (n.choose (d n)) +
            (-(1:ℝ)/2) * Real.log Q := by
        unfold u V E M
        rw [Real.log_div hn'.ne' hd'.ne']
        field_simp
        ring
      linarith
  have hmid : Tendsto (fun n => Real.log (homogeneousBohrRadius q n (d n)) - M n)
      atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
        (hcalc.mono fun _ h => h.1) (hcalc.mono fun _ h => h.2)
  apply (Real.tendsto_exp_nhds_zero_nhds_one.comp hmid).congr'
  filter_upwards [hevent] with n hn
  obtain ⟨hn,hdn,hdle⟩ := hn
  have hn' : 0 < (n : ℝ) := by positivity
  have hd' : 0 < (d n : ℝ) := by positivity
  have hB : 0 < optimalUniformBH q (d n) := by linarith [(optimalUniformBH_bounds q hdn).1]
  have hc : 0 < (n.choose (d n) : ℝ) := by exact_mod_cast Nat.choose_pos hdle
  have hlop : 0 < (optimalUniformBH q (d n)) ^ (-(d n : ℝ)⁻¹) *
      (n.choose (d n) : ℝ) ^ (-((d n : ℝ)-1)/(2*(d n : ℝ)^2)) *
      Q ^ (-((d n : ℝ)-1)/(2*(d n : ℝ))) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hB _) (Real.rpow_pos_of_pos hc _))
        (Real.rpow_pos_of_pos hQ _)
  have hR : 0 < homogeneousBohrRadius q n (d n) :=
    hlop.trans_le (homogeneousBohrLower_binomial q n (d n) hq hdn hdle)
  have hscale : 0 < bohrScale q n (d n) := by
    unfold bohrScale
    have hpos : 0 < (q : ℝ)-1 := hQ
    positivity
  have hm : Real.log (bohrScale q n (d n)) = M n := by
    unfold bohrScale
    have hpos : 0 < (d n : ℝ) / (Real.exp 1 * Q * n) := by positivity
    change Real.log ((n : ℝ) ^ (1/(2*(d n : ℝ))) *
      Real.sqrt ((d n : ℝ)/(Real.exp 1 * Q * n))) = _
    rw [Real.log_mul (Real.rpow_pos_of_pos hn' _).ne' (Real.sqrt_pos.2 hpos).ne',
      Real.log_rpow hn', Real.log_sqrt hpos.le,
      Real.log_div hd'.ne' (by positivity : (Real.exp 1 * Q * n) ≠ 0),
      Real.log_mul (by positivity : Real.exp 1 * Q ≠ 0) hn'.ne',
      Real.log_mul (Real.exp_pos 1).ne' hQ.ne', Real.log_exp]
    unfold M
    ring
  change Real.exp (Real.log (homogeneousBohrRadius q n (d n)) - M n) = _
  rw [← hm, Real.exp_sub, Real.exp_log hR, Real.exp_log hscale]

/-- The full joint asymptotic formula (6.7), for fixed q and any d→∞, d=o(n). -/
theorem bohrAsymptotic (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => (d n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => homogeneousBohrRadius q n (d n) / bohrScale q n (d n))
      atTop (𝓝 1) :=
  bohrAsymptotic_of_binomial q hq d hd hsmall (binomialLogAsymptotic d hd hsmall)


end CyclicBH

#print axioms CyclicBH.bohrAsymptotic_of_binomial

#print axioms CyclicBH.bohrAsymptotic
