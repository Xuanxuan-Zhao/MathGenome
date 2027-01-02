import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftBundleGeometry

namespace IndexGeometry.GEO12.CornerTensorAction.Spec
open LiftBundleGeometry

def existsAction : Prop :=
  ∀ (d : BundleData) [Subsingleton d.K.G] (J : ProductAction d) (C : Coeff d.Z d.E' d.R),
    ∃ Z : LinearAction J.z C.total,
      TensorAction C J.i J.globalChart J.e' J.f' Z J.product

end IndexGeometry.GEO12.CornerTensorAction.Spec
