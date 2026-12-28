import BHProgressions.ZZConcentrationTorus
import BHProgressions.ExplicitDegree
import BHProgressions.Threshold
namespace BHProgressions.DegreeTail
open ConcentrationTorus

noncomputable def C (N : ℕ) : ℝ := 25 * (N : ℝ) * ((N-1 : ℕ) : ℝ)
noncomputable def kappa (N : ℕ) : ℝ := 1 / (16 * (((N-1 : ℕ):ℝ)^3) + 1)
noncomputable def theta (N : ℕ) : ℝ := (kappa N / C N)^((2 : ℕ)^(N-2))

theorem C_pos (N : ℕ) (hN : 3 ≤ N) : 0 < C N := by
  have h1 : 0 < N := by omega
  have h2 : 0 < N-1 := by omega
  unfold C
  positivity
theorem kappa_pos (N : ℕ) : 0 < kappa N := by
  unfold kappa
  positivity
theorem kappa_lt_half (N : ℕ) (hN : 3 ≤ N) : kappa N < 1/2 := by
  have h1 : 1 ≤ N := by omega
  have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  unfold kappa
  rw [Nat.cast_sub h1]
  simpa using ExplicitDegree.kappa_lt_half (N : ℝ) h3
theorem kappa_lt_C (N : ℕ) (hN : 3 ≤ N) : kappa N < C N := by
  have hn : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hJnat : 2 ≤ N-1 := by omega
  have hJ : (2:ℝ) ≤ ((N-1:ℕ):ℝ) := by exact_mod_cast hJnat
  have hprod : (3:ℝ)*2 ≤ (N:ℝ)*((N-1:ℕ):ℝ) :=
    mul_le_mul hn hJ (by norm_num) (by positivity)
  have hk := kappa_lt_half N hN
  unfold C
  nlinarith
theorem theta_pos (N : ℕ) (hN : 3 ≤ N) : 0 < theta N := by
  unfold theta
  exact pow_pos (div_pos (kappa_pos N) (C_pos N hN)) _
theorem theta_lt_one (N : ℕ) (hN : 3 ≤ N) : theta N < 1 := by
  have hx0 : 0 ≤ kappa N / C N := (div_pos (kappa_pos N) (C_pos N hN)).le
  have hx1 : kappa N / C N < 1 := (div_lt_iff₀ (C_pos N hN)).2 (by
    simpa using kappa_lt_C N hN)
  have he : 0 < (((2:ℕ)^(N-2) : ℕ):ℝ) := by positivity
  have h := Real.rpow_lt_rpow hx0 hx1 he
  simpa only [Real.rpow_natCast, Real.one_rpow, one_pow, theta] using h
theorem cutoff_identity (N : ℕ) (hN : 3 ≤ N) :
    C N * Real.rpow (theta N) ((1/2:ℝ)^(N-2)) = kappa N := by
  exact ExplicitDegree.cutoff_identity (C N) (kappa N) (N-2)
    (C_pos N hN) (kappa_pos N)
theorem degree_cutoff (N m : ℕ) (hN : 3 ≤ N) (hm : 0 < m)
    (hcut : Int.ceil (Real.log (N:ℝ) / Real.log (1+theta N)) + 1 ≤ (m:ℤ)) :
    Real.rpow (N:ℝ) (1/(m:ℝ)) - 1 < theta N := by
  have h := ExplicitDegree.ceiling_cutoff (N:ℝ) (theta N) (m:ℤ) (theta_pos N hN) hcut
  apply Threshold.log_threshold (N:ℝ) (theta N) (m:ℝ)
    (by positivity) (theta_pos N hN) (by positivity)
  simpa using h

theorem small_tail {d m : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (hm : 0 < m) (hbox : Parseval.Bounded m S) (hN : 3 ≤ S.card)
    (hE : Deletion.energy S c = 1)
    (hcut : Int.ceil (Real.log (S.card:ℝ) / Real.log (1+theta S.card)) + 1 ≤ (m:ℤ))
    (hDef : (q S c)^2 ≤ Real.rpow (S.card:ℝ) (1/(m:ℝ)))
    (a : Exponent d) (hmax : ∀ j ∈ S, ‖c j‖ ≤ ‖c a‖) :
    1 - ‖c a‖^2 < kappa S.card := by
  let delta : ℝ := (q S c)^2 - 1
  have hP := parseval_bound S c hbox
  rw [hE] at hP
  have hd0 : 0 ≤ delta := by dsimp [delta]; linarith
  have hdsmall : delta < theta S.card := by
    have hh := degree_cutoff S.card m hN hm hcut
    dsimp [delta]
    linarith
  have hd1 : delta ≤ 1 := le_of_lt (hdsmall.trans (theta_lt_one S.card hN))
  have h2 : 2 ≤ S.card := by omega
  have hConc := concentration_torus S c delta hbox h2 hE hd0 hd1
    (show (q S c)^2 - 1 ≤ delta from le_rfl) a hmax
  have hx : 0 < (1/2:ℝ)^(S.card-2) := by positivity
  exact Threshold.tail_below_threshold (C S.card) delta (theta S.card)
    ((1/2:ℝ)^(S.card-2)) (1-‖c a‖^2) (kappa S.card) (C_pos S.card hN)
    hd0 hdsmall hx hConc (cutoff_identity S.card hN)

end BHProgressions.DegreeTail
#print axioms BHProgressions.DegreeTail.C_pos
#print axioms BHProgressions.DegreeTail.kappa_pos
#print axioms BHProgressions.DegreeTail.kappa_lt_half
#print axioms BHProgressions.DegreeTail.kappa_lt_C
#print axioms BHProgressions.DegreeTail.theta_pos
#print axioms BHProgressions.DegreeTail.theta_lt_one
#print axioms BHProgressions.DegreeTail.cutoff_identity
#print axioms BHProgressions.DegreeTail.degree_cutoff
#print axioms BHProgressions.DegreeTail.small_tail
