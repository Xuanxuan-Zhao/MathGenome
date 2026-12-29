import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Meromorphic.Basic

open Complex
open Real (pi)
namespace JointExpansions.AN14.Specs

def gaussMultiplication : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    Meromorphic (fun z : ℂ => ∏ j ∈ Finset.range m, Gamma (z + j / (m : ℂ))) ∧
    ∀ z : ℂ, (∏ j ∈ Finset.range m, Gamma (z + j / (m : ℂ))) =
      (2 * (pi : ℂ)) ^ (((m : ℂ) - 1) / 2) * (m : ℂ) ^ (1 / 2 - m * z) * Gamma (m * z)

def legendreDuplication : Prop :=
  ∀ z : ℂ, Gamma z * Gamma (z + 1 / 2) =
    (2 : ℂ) ^ (1 - 2 * z) * (Real.sqrt pi : ℂ) * Gamma (2 * z)

end JointExpansions.AN14.Specs
