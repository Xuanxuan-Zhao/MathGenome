import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTCycles

namespace A056.OTCycles

-- Reuse the predicates available to downstream independent specifications.
abbrev CostCyclicallyMonotone {X : Type*} {Y : Type*}
    (c : X × Y → EReal) (Γ : Set (X × Y)) : Prop :=
  A056.CostCyclicallyMonotone c Γ

abbrev InnerCyclicallyMonotone {d : ℕ} (Γ : Set (E d × E d)) : Prop :=
  A056.InnerCyclicallyMonotone Γ

end A056.OTCycles
