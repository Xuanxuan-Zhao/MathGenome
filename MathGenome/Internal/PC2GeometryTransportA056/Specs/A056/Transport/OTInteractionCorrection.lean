import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInterpolation
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory
namespace A056.OT

variable {d : ℕ}

def interaction (W : E d → ℝ) (μ : ProbabilityMeasure (E d)) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, W (z.1 - z.2) ∂(μ : Measure (E d)).prod (μ : Measure (E d))

def barycenter (μ : ProbabilityMeasure (E d)) : E d :=
  ∫ x, x ∂(μ : Measure (E d))

namespace Spec

def interactionType := ∀ {d : ℕ}, (E d → ℝ) → ProbabilityMeasure (E d) → ℝ
def barycenterType := ∀ {d : ℕ}, ProbabilityMeasure (E d) → E d

def displacementVariance : Prop :=
  ∀ {d : ℕ} (μ ν : Pp (E d) 2 (by norm_num)) (π : ProbabilityMeasure (E d × E d)),
    IsPowerOptimal μ ν π →
    (∫ z, ‖(z.1.2 - z.1.1) - (z.2.2 - z.2.1)‖ ^ 2
      ∂(π : Measure (E d × E d)).prod (π : Measure (E d × E d))) =
      2 * (Wp μ ν ^ 2 - ‖barycenter ν.law - barycenter μ.law‖ ^ 2)

def interactionCorrection : Prop :=
  ∀ {d : ℕ} (W : E d → ℝ) (L : ℝ), Continuous W → (∀ x, W (-x) = W x) →
    (∃ C : ℝ, ∀ x, |W x| ≤ C * (1 + ‖x‖ ^ 2)) →
    ConvexOn ℝ Set.univ (fun x => W x - L / 2 * ‖x‖ ^ 2) →
    ∀ (μ ν : Pp (E d) 2 (by norm_num)) (π : ProbabilityMeasure (E d × E d)),
    IsPowerOptimal μ ν π → ∀ t : unitInterval,
    interaction W (interpolationLaw π t) ≤
      (1 - (t : ℝ)) * interaction W μ.law + (t : ℝ) * interaction W ν.law -
      L / 2 * (t : ℝ) * (1 - (t : ℝ)) *
        (Wp μ ν ^ 2 - ‖barycenter ν.law - barycenter μ.law‖ ^ 2)

end Spec
end A056.OT
