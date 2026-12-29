import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open Filter Real
open scoped Topology

namespace JointExpansions.AN14.Specs

def multiplicationConstant : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    Tendsto (fun x : ℝ => (m : ℝ) ^ x *
      (∏ j ∈ Finset.range m, Gamma ((x + j) / m)) / Gamma x)
      atTop (𝓝 ((2 * π) ^ (((m : ℝ) - 1) / 2) * √(m : ℝ)))

end JointExpansions.AN14.Specs
