import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PointedKernel

namespace IndexGeometry.GEO12.SmoothKernelExhaustion

def result : Prop :=
  ∀ {M : Manifold}, M.model.boundary M = ∅ → ∀ q : M,
    ∃ D : ℕ → Set M, PointedKernel.Exhaustion q D

end IndexGeometry.GEO12.SmoothKernelExhaustion
