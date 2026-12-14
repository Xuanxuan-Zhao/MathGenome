import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.OrbitBound

namespace LocalUniformity.LogSarnakSpec

universe u

/-- Logarithmically averaged Sarnak cancellation, uniformly over all initial
points and all admissible windows with sufficiently large logarithmic length. -/
def logSarnakStatement : Prop :=
  ∀ {Y : Type u} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y), Continuous T → HasZeroOrbitBallEntropy T →
    ∀ (F : Y → ℂ), Continuous F →
    ∀ (w : ArithmeticSequence), BoundedPeriodic w →
    ∀ (f : ArithmeticSequence), (f = liouville ∨ f = moebius) →
    UniformlyVanishesOn (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd
      (fun x => ⨆ y : Y, ‖logAverage x.1 x.2
        (fun n => w n * f n * F ((T^[n]) y))‖)

end LocalUniformity.LogSarnakSpec
