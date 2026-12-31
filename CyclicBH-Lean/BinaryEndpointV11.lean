import EndpointV11
import BinaryPottsV11
namespace CyclicBH
/-- Proposition 4.6 for q=2, with no external hypercontractivity hypothesis. -/
theorem binaryOptimalEndpointRecurrence (d : ℕ) (hd : 1 ≤ d) :
    optimalUniformBH 2 d ≤ optimalUniformBH 2 1 *
      (2:ℝ)^(3*gammaPotts 2*((d:ℝ)-1)) * (Nat.choose (2*d) 2:ℝ) :=
  optimalEndpointRecurrence 2 d (by decide) hd
    (fun n => binaryPottsHC n (3/2) (by norm_num) (by norm_num))
end CyclicBH
