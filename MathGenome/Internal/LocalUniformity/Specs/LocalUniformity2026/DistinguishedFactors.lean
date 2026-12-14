import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeK
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace LocalUniformity.DistinguishedFactorsSpec

/-- The two distinguished functions are arbitrary. Each remaining factor
is bounded by one and has a unit slope on the finite cyclic ring. -/
def twoDistinguishedFactorsStatement : Prop :=
  ∀ (S : ℕ) [NeZero S] (r : ℕ) (_ : 1 ≤ r)
    (c : Fin r → (ZMod S)ˣ) (f v : ZMod S → ℂ) (g : Fin r → ZMod S → ℂ),
    (∀ i z, ‖g i z‖ ≤ 1) →
    ‖finiteAverage Finset.univ (fun xy : ZMod S × ZMod S =>
      f xy.1 * v xy.2 * ∏ i, g i (xy.1 + (c i : ZMod S) * xy.2))‖ ≤
      CubeSpec.groupGowers (r + 1) f * CubeSpec.groupGowers (r + 1) v

end LocalUniformity.DistinguishedFactorsSpec
