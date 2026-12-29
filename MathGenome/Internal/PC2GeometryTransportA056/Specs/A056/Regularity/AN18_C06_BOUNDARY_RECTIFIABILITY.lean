import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OrientedData

namespace A056.Flat.Spec

/-- Corollary 6.10 on arbitrary open domains, including degree zero. -/
def boundaryRectifiability : Prop :=
  ∀ {N : ℕ} {U : TopologicalSpace.Opens (E N)} {m : ℤ} (T : Current U m),
    IsIntegerRectifiable T → HasLocallyFiniteMass T →
    HasLocallyFiniteMass (currentBoundary T) → IsLocallyIntegral T

end A056.Flat.Spec
