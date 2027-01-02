import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottTrace

namespace IndexGeometry.GEO12.Support.BottSignTrace.Spec
open D01_03 LiftBundleGeometry

def sign_trace : Prop :=
  ∀ (K : CompactGroup), MatrixGroup K →
    ∀ (a : K.G →* ℤˣ), IsLocallyConstant a →
    ∀ (j : K.G →* (ℝ ≃ₗᵢ[ℝ] ℝ)), (∀ g x, j g x = (a g : ℤ) • x) →
      BottTrace K j (fun g => char (unitIndex ℤˣ) (a g))

end IndexGeometry.GEO12.Support.BottSignTrace.Spec
