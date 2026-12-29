import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D02_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CompactBM

namespace A056.Transport

/-- AN-20, Theorem 3.3.4, including null sets and endpoint times. -/
theorem euclideanBrunnMinkowski : euclideanBrunnMinkowskiSpec := by
  intro d hd A B hA hB hAc hBc t ht
  exact CompactBM.inequality hd A B hAc hBc hA hB t ht

end A056.Transport
