import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFiniteGaps
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTExhaustGaps

open MeasureTheory Set
namespace Specs.A056.Transport.Profile
open SineModel

def lowerBound : Prop :=
  ∀ K N : ℝ, 0 < K → 1 < N → ∀ E : Set ℝ, MeasurableSet E → E ⊆ Icc 0 (length K N) →
    ENNReal.ofReal (J K N ((m K N).real E)) ≤ content K N E

def endpointEquality : Prop :=
  ∀ K N : ℝ, 0 < K → 1 < N → ∀ v ∈ Icc (0 : ℝ) 1,
    let A := Icc 0 (invF K N v)
    let B := Icc (invF K N (1-v)) (length K N)
    (m K N).real A = v ∧ content K N A = ENNReal.ofReal (J K N v) ∧
    (m K N).real B = v ∧ content K N B = ENNReal.ofReal (J K N v)

end Specs.A056.Transport.Profile
