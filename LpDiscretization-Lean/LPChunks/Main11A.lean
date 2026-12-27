import LPChunks.Main08
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators Topology

/-- Complementarity and the Euler pairing give an explicit formula
for the multiplier even across active/inactive transitions. -/
theorem multiplier_explicit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a v : E) (T lam : ℝ) (hT : 0 < T)
    (he : lam*T = @inner ℝ E _ (a-v) v) :
    lam = @inner ℝ E _ (a-v) v / T :=
  (eq_div_iff (ne_of_gt hT)).2 he

/-- Once the projections converge, the multipliers converge directly
by their explicit formula; no compactness argument for multipliers
or separate passage to the normal equation is required. -/
theorem multiplier_tendsto_of_projection
    {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l : Filter A) (a v : E) (V : A → E) (lam : ℝ) (Lam : A → ℝ)
    (T : ℝ) (hT : 0 < T)
    (hv : Filter.Tendsto V l (𝓝 v))
    (he : ∀ i, Lam i*T = @inner ℝ E _ (a-V i) (V i))
    (he0 : lam*T = @inner ℝ E _ (a-v) v) :
    Filter.Tendsto Lam l (𝓝 lam) := by
  have hres : Filter.Tendsto (fun i => a-V i) l (𝓝 (a-v)) :=
    tendsto_const_nhds.sub hv
  have hpair : Filter.Tendsto
      (fun i => @inner ℝ E _ (a-V i) (V i)) l
      (𝓝 (@inner ℝ E _ (a-v) v)) := hres.inner hv
  have hdiv := hpair.div_const T
  have hfun : Lam = fun i => @inner ℝ E _ (a-V i) (V i)/T := by
    funext i
    exact multiplier_explicit a (V i) T (Lam i) hT (he i)
  rw [hfun, multiplier_explicit a v T lam hT he0]
  exact hdiv

/-- Algebraic form of the two saddle inequalities in the manuscript.
Here f and g are the objective and constraint at the first parameter,
and g' is the constraint at the second parameter. The two Lagrangian
minimality inequalities and complementarity are explicit hypotheses. -/
theorem balance_saddle_sandwich
    (f_v f_w g_v g_w gp_v gp_w lam mu : ℝ)
    (hmin : f_v+lam*g_v ≤ f_w+lam*g_w)
    (hmin' : f_w+mu*gp_w ≤ f_v+mu*gp_v)
    (hcomp : lam*g_v = 0) (hcomp' : mu*gp_w = 0)
    (hcross : gp_w = 0 ∨ lam = 0 ∨ gp_w ≤ 0)
    (hcross' : g_v = 0 ∨ mu = 0 ∨ g_v ≤ 0)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    lam*(gp_w-g_w) ≤ f_w-f_v ∧ f_w-f_v ≤ mu*(gp_v-g_v) := by
  have hgw : lam*gp_w ≤ 0 := by
    rcases hcross with h | h | h
    · simp [h]
    · simp [h]
    · exact mul_nonpos_of_nonneg_of_nonpos hlam h
  have hgv : mu*g_v ≤ 0 := by
    rcases hcross' with h | h | h
    · simp [h]
    · simp [h]
    · exact mul_nonpos_of_nonneg_of_nonpos hmu h
  constructor <;> nlinarith only [hmin,hmin',hcomp,hcomp',hgw,hgv]

/-- The manuscript's saddle comparison in its feasible-point form. -/
theorem balance_feasible_saddle_sandwich
    (f_v f_w g_v g_w gp_v gp_w lam mu : ℝ)
    (hmin : f_v+lam*g_v ≤ f_w+lam*g_w)
    (hmin' : f_w+mu*gp_w ≤ f_v+mu*gp_v)
    (hcomp : lam*g_v = 0) (hcomp' : mu*gp_w = 0)
    (hv : g_v ≤ 0) (hw : gp_w ≤ 0)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    lam*(gp_w-g_w) ≤ f_w-f_v ∧ f_w-f_v ≤ mu*(gp_v-g_v) :=
  balance_saddle_sandwich f_v f_w g_v g_w gp_v gp_w lam mu
    hmin hmin' hcomp hcomp' (Or.inr (Or.inr hw)) (Or.inr (Or.inr hv)) hlam hmu

#print axioms multiplier_explicit
#print axioms multiplier_tendsto_of_projection
#print axioms balance_saddle_sandwich
#print axioms balance_feasible_saddle_sandwich

end PTInterlace

