import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottTrace

noncomputable section
namespace IndexGeometry.GEO12.Support.BottRotationTrace.Spec
open D01_03 LiftBundleGeometry
open scoped _root_.Manifold ContDiff

def rotation_trace : Prop :=
  ∀ {K : CompactGroup}, MatrixGroup K → ∀ (a : K.G →* Circle),
    ContMDiff K.G.model (𝓡 1) ∞ a →
    ∀ (j : K.G →* (ℂ ≃ₗᵢ[ℝ] ℂ)), (∀ g z, j g z = (a g : ℂ) * z) →
    BottTrace K j (fun g => char RotationBlock.trivial (a g))

end IndexGeometry.GEO12.Support.BottRotationTrace.Spec
