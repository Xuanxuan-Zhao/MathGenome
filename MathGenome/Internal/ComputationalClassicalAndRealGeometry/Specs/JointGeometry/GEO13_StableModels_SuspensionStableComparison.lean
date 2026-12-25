import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels_SuspensionGeometry

open CategoryTheory
open JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs

universe u

namespace JointGeometry.StableModels.SuspensionStableComparison.Specs.Expected

/-- Levelwise reduced suspension and forward shift are naturally isomorphic
after localizing at stable homotopy isomorphisms. -/
def suspensionLocalizationIso : Prop :=
  Nonempty ((suspensionFunctor.{u} ⋙ stableLocalization) ≅
    (forwardShiftFunctor.{u} ⋙ stableLocalization))

end JointGeometry.StableModels.SuspensionStableComparison.Specs.Expected
