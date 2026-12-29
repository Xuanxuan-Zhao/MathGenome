import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RadialDifferential
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
open MeasureTheory Set
namespace A056.Varifold.RadialSpec

def identity : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (a : E N) (R : ℝ),
  V.admissibleRadius a R →
  ∀ lam : LocalVectorMeasure U (E N), V.HasNegativeFirstVariation lam →
  ∀ W : RCOpen U, {x : U | ‖x.val - a‖ < R} ⊆ W.val →
  ∀ s r : ℝ, 0 < s → s < r → r < R →
  (V.massRatio a r).toReal - (V.massRatio a s).toReal =
    (∫ z in {z : GrassmannBundle U m | ‖z.1.val - a‖ ∈ Ico s r},
      ‖perpProj z.2 (z.1.val - a)‖ ^ 2 / ‖z.1.val - a‖ ^ (m+2) ∂V.val) +
    ∫ t in Ico s r, radialMoment lam W a t / t ^ (m+1)

def exponential : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (a : E N) (R : ℝ),
  V.admissibleRadius a R →
  ∀ lam : LocalVectorMeasure U (E N), V.HasNegativeFirstVariation lam →
  ∀ A : ℝ, (∀ t ∈ Ioo 0 R,
    (lam.variation {x : U | ‖x.val - a‖ < t}).toReal ≤ A * (V.ballMass a t).toReal) →
  MonotoneOn (fun t => Real.exp (A*t) * (V.massRatio a t).toReal) (Ioo 0 R)

end A056.Varifold.RadialSpec
