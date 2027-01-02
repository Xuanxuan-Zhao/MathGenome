import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesPowerColumns
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Compactification.OnePoint.Basic

open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open scoped OnePoint
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesColumnStagesSpec
open TriangleSpec
open private sphereZeroCW from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

/-- The finite bouquet includes the empty family and dimension zero. -/
def result : Prop :=
  ∀ (J : Type) [Finite J] (m : ℕ),
    let X := based (OnePoint (Σ _ : J, Fin m → ℝ)) ∞
    ∃ h : IsCGWH X, ∃ i : J →
      (L.obj (convenientShift (m : ℤ) (convenientSuspensionSpectrum sphereZeroCW.{0})) ⟶
        L.obj (Sequential.suspensionSpectrumOf ⟨X,h⟩)),
      Nonempty (IsColimit (Cofan.mk _ i))

end IndexGeometry.TOP05.JamesPowerOperations.JamesColumnStagesSpec
