import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTCycles

namespace A056.OTQuadraticCyclesSpec

def quadraticCycles : Prop :=
  ∀ {d : ℕ} (Γ : Set (E d × E d)),
    CostCyclicallyMonotone (fun p => ((‖p.1 - p.2‖ ^ 2 / 2 : ℝ) : EReal)) Γ ↔
      InnerCyclicallyMonotone Γ

end A056.OTQuadraticCyclesSpec
