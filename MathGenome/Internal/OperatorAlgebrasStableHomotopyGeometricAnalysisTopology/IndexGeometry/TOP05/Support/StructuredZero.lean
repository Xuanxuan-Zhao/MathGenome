import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StructuredZeroCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StructuredPerturbation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StructuredTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StructuredRecollapse

/-! Finite-stage transverse inverse images for structured Pontryagin–Thom theory. -/
namespace IndexGeometry.TOP05.StructuredZero

theorem approximation : StructuredZeroSpec.approximation :=
  StructuredPerturbation.approximation

theorem extraction : StructuredZeroSpec.extraction :=
  StructuredZeroCore.extraction

/-- The trace of the perturbed homotopy has the prescribed end cycles on
its constant bands. The reparametrization still witnesses label preservation. -/
theorem relative : StructuredZeroSpec.relative := by
  intro G r q ha X _ _ n d f g A B hf hg hA hB H hH
  obtain ⟨K, hK, hrel, bands, labels, regular⟩ :=
    StructuredPerturbation.perturbSlab G r q ha X n d f g A B hf hg hA hB H hH
  exact ⟨K, hK, hrel, bands, labels,
    StructuredTrace.traceOfRegularSlab G r q ha X n d f g A B hf hg hA hB K hK bands regular⟩

theorem stabilization : StructuredZeroSpec.stabilization :=
  StructuredZeroCore.stabilization

theorem inverse : StructuredZeroSpec.inverse :=
  StructuredRecollapse.inverse

end IndexGeometry.TOP05.StructuredZero
