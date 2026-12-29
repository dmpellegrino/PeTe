import Qudit_B_Basis
import Qudit_B_Ortho
import Qudit_B_End
import Qudit_B_Bridge

namespace QuditMainIntegration
open QuditStep
set_option maxHeartbeats 1200000
theorem exact_degree_BH_lower (K d : ℕ) (hK : 2 ≤ K) (hd : 0 < d) :
    ((1/12288:ℝ)/2/128)^d * (K:ℝ)^(((d:ℝ)+3)/4) ≤ BHConstant K d := by
  have hk := lt_of_lt_of_le (by decide : 0 < 2) hK
  letI : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hk
  obtain ⟨q,hpow,hqu,hql,H,hs,ht,ho,hbound⟩ := QuditOrtho.local_family hK
  have hq : 0 < q := by obtain ⟨r,hr⟩ := hpow; rw [hr]; positivity
  letI : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  have hh : 0 < (K^2-1)/q := by
    have hk' : (0:ℝ) < K := by exact_mod_cast hk
    have h := groupSize hK hq hqu
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < K/4) h)
  obtain ⟨g⟩ := groups_exist K q
  obtain ⟨X,hid,hX,hex⟩ := spread H hs ht (by
    intro i j
    rw [ho]
    by_cases he : i=j <;> simp [he]) g hh
  have hc : ∃ m : ℕ, Fintype.card (Fin q) = 2^m := by simpa using hpow
  obtain ⟨s,old⟩ := build H hc (d-1)
  rw [Nat.sub_add_cancel hd] at old
  obtain ⟨n,N,f,u,hn,hN,hu,he⟩ := bridge old hh X hid g hex
  apply end_lower hK hd hq hqu hql hn (fun _ => X) (hX n) f u hN hu
  rw [he]
  exact normalized_bound hs (by norm_num : (0:ℝ) ≤ 128) hbound old

theorem exact_degree_BH_two_sided :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ K d : ℕ, 2 ≤ K → 1 ≤ d →
      c^d * (K:ℝ)^(((d:ℝ)+3)/4) ≤ BHConstant K d ∧
      BHConstant K d ≤ C^d * (K:ℝ)^(((d:ℝ)+3)/4) :=
  ⟨(1/12288:ℝ)/2/128, universalConstant, by norm_num, universalConstant_pos,
    fun K d hK hd => ⟨exact_degree_BH_lower K d hK hd, exact_degree_BH_upper K d hK hd⟩⟩

#print axioms exact_degree_BH_lower
#print axioms exact_degree_BH_two_sided
end QuditMainIntegration
