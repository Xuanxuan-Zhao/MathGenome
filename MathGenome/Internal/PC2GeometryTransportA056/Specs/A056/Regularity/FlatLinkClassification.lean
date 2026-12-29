import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SmoothLinkData

open scoped InnerProductSpace
open A056.SmoothLink

namespace A056.FlatLinkClassificationSpec

def classification : Prop :=
  ∀ {m : ℕ} {S : Set (E (m+1))} {T : E (m+1) → Submodule ℝ (E (m+1))}
    {ν : E (m+1) → E (m+1)}, 2 ≤ m → IsLink S T → S.Nonempty → IsCompact S →
    LinkNormal S T ν →
    (∀ x ∈ S, ∀ a : Fin 2 → E (m+1), (∀ i, a i ∈ T x) → secondForm S T ν x a = 0) →
    IsConnected S ∧ ∀ x ∈ S, (∀ y ∈ S, ν y = ν x) ∧
      connectedComponentIn S x = {y | ‖y‖ = 1 ∧ ⟪ν x, y⟫_ℝ = 0}

end A056.FlatLinkClassificationSpec
