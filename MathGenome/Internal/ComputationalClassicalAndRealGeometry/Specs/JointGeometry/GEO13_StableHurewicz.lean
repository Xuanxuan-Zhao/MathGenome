import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableChains
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement

open CategoryTheory CategoryTheory.Limits
open JointGeometry.CWReplacement.Specs (HasCWStructure)
open JointGeometry.Spectra.Specs (Spectrum stablePi)
open JointGeometry.StableChains.Specs (integralHomology)

universe u

namespace JointGeometry.StableHurewicz.Specs.Expected

/-- In the first possible nonzero degree of a connective CW spectrum, stable
homotopy agrees with integral ordinary homology. The integral homology groups
below that degree vanish. -/
def stableHurewicz : Prop :=
  ∀ (E : Spectrum.{u}), HasCWStructure E →
    (∀ j : ℤ, j < 0 → Subsingleton (stablePi E j)) →
    ∀ k : ℤ, (∀ j : ℤ, j < k → Subsingleton (stablePi E j)) →
      (∀ j : ℤ, j < k → IsZero (integralHomology E j)) ∧
      Nonempty (stablePi E k ≃+ integralHomology E k)

end JointGeometry.StableHurewicz.Specs.Expected
