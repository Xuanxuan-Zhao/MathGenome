import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtOppData

namespace YeChenII.OpOppositeSpec

open Filter
open DiskSpec (S UnitPhase)
open RatdefsSpec (Rat)
open CoefficientSpec (SphereCoefficient)
open RtOppDataSpec (OppositePair)

/-- Proposition 11.1. In charts with a unit constant field limit, two positive
iterates cannot give opposite infinitesimal translations with locally uniform
errors relative to their respective step sizes. The filter can be the ordinary
sequence filter or the free ultrafilter used in the source conventions. -/
def oppositeTranslationsImpossible_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (μ : SphereCoefficient Set.univ)
    (l : Filter ℕ) (D : Set ℂ) (P : ℕ → ℂ → S)
    (ν : UnitPhase) (jMinus jPlus : ℕ → ℕ) (a b : ℕ → ℝ),
    ¬ OppositePair hd f μ l D P ν jMinus jPlus a b

end YeChenII.OpOppositeSpec
