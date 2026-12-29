import DistanceF
import CodeF
import AlphabetF
import EntropyF
namespace TypicalBH
open Real Filter
theorem packF {d : ℕ} (hd : 0 < d) : packingF (d+1) := by
  intro η he
  have ht : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [entropyF hd he,ht.eventually (eventually_ge_atTop (100*((d:ℝ)+1)^2))]
    with m h hm
  obtain ⟨q,hq,hc,hb⟩ := h
  let _ : NeZero q := ⟨hq.ne'⟩
  let M := ⌈exp ((1-η)*heightF (d+1) m)⌉₊
  obtain ⟨w,hw⟩ := codeF (A := Fin d → Fin q) (m := m) (M := M)
    (L := (m:ℝ)/log m) (by simpa [M,Fintype.card_fun] using hc)
  obtain ⟨z,hz⟩ := alphabetF (d := d) hq
  refine ⟨fun i => wordF z (w i),?_⟩
  intro i j hij
  exact (distanceF z (w i) (w j) (by omega) hz).trans (decayF hq hm hb (hw i j hij))
#print axioms packF
end TypicalBH
