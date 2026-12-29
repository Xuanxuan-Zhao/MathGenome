import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C02_LIPSCHITZ_JACOBIANS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RademacherPart
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LinearSlices
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.GramVolumes

namespace A056

theorem lipschitzJacobians : LipschitzJacobiansSpec.statement := by
  refine ⟨@rademacherPart, GramVolumes.image, GramVolumes.nullRange,
    LinearSlices.formula, ?_⟩
  intro d A
  obtain ⟨hc, hr⟩ := GramVolumes.square A
  exact ⟨hc.trans hr.symm, hr⟩

end A056
