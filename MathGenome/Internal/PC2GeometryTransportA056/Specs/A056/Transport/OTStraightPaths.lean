import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPaths
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInterpolation

open MeasureTheory
open scoped unitInterval
namespace A056.Transport
open A056.OT

namespace StraightSpec

def straightPaths : Prop :=
  ∀ {d : ℕ} (x y : E d), ∃ γ : Geo (E d),
    Geo.endpoints γ = (x, y) ∧
    (∀ t : I, Geo.eval t γ = interpolatePoint t (x, y)) ∧
    ∀ η : Geo (E d), Geo.endpoints η = (x, y) → η = γ

def straightMarginal : Prop :=
  ∀ {d : ℕ} [MeasurableSpace (Geo (E d))] [BorelSpace (Geo (E d))]
    (P : ProbabilityMeasure (Geo (E d))) (t : I),
    P.map (Geo.eval t) = interpolationLaw (P.map Geo.endpoints) t

end StraightSpec
end A056.Transport
