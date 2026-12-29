import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.FiberData

namespace A056.CompactFiberMassSpec

def measurable_compact_fiber_mass : Prop :=
  ∀ {n k : ℕ} (l : ℕ) {K : Set (E n)} {f : E n → E k},
    IsCompact K → ContinuousOn f K → Measurable (fun y => H l (fiber K f y))

end A056.CompactFiberMassSpec
