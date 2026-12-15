import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineLogBridge
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs

namespace OrdinaryV89.AffineUnitFormsSpec

/-- The fixed-order weighted affine cancellation for completely multiplicative
unit-modulus factors, with the window test imposed only on the first factor. -/
def unitFormsStatement : Prop :=
  ∀ {k : ℕ} (v : AffineRecords.Factors k),
    C_s k (v.seq (AffineLogBridgeSpec.first v)) →
    ∀ L : Fin k → AffineForm, Function.Injective (fun j => (L j).ratio) →
      WeightedAffineCancellation L v.seq

end OrdinaryV89.AffineUnitFormsSpec
