import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_06
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Hilbert.Projection

namespace JointAnalysis.AN07.C01_06

open ExpandedFA.Hilbert

theorem nearest_points : Spec.NearestPoints :=
  ⟨Projection.existsUnique_nearestPoint,
   Projection.convexProjection_spec,
   Projection.minimizer_iff_variational,
   Projection.eq_convexProjection_iff_variational,
   Projection.convexProjection_nonexpansive⟩

theorem orthogonal_decomposition : Spec.OrthogonalDecomposition :=
  ⟨Projection.closed_subspace_decomposition,
   Projection.closed_subspace_projection,
   Projection.orthogonalProjection_eq_convexProjection⟩

theorem double_orthogonal : Spec.DoubleOrthogonal :=
  Projection.double_orthogonal_eq_closure

end JointAnalysis.AN07.C01_06
