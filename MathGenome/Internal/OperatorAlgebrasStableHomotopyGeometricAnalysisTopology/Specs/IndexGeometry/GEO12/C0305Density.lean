import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_03

noncomputable section
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.Heat.C03_05
open Geometry Sobolev Radial

def densityJetType : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (_μ : Volume A.g)
    {r : ℝ} (P : Normal A.g r),
    ∀ (y : M) (v : X M) (b : Frame M y), orthonormal A.g y b →
      let f := fun t : ℝ => (Real.sqrt (jac A P y (t • v) b))⁻¹
      HasDerivAt f 0 0 ∧ HasDerivAt (deriv f) (ricci A.g y v v / 6) 0

end IndexGeometry.GEO12.Heat.C03_05
