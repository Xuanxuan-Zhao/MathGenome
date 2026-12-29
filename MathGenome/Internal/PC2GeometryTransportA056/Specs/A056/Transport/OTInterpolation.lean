import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Topology.UnitInterval

open MeasureTheory
noncomputable section
namespace A056.OT

variable {d : ℕ} {p : ℝ} {hp : 1 ≤ p}

def interpolatePoint (t : ℝ) (z : E d × E d) : E d :=
  (1 - t) • z.1 + t • z.2

def interpolationLaw (π : ProbabilityMeasure (E d × E d)) (t : unitInterval) :
    ProbabilityMeasure (E d) :=
  π.map (interpolatePoint (t : ℝ))

/-- A single plan represents the entire curve, including both endpoints. -/
def IsDisplacementInterpolation (μ ν : Pp (E d) p hp)
    (γ : unitInterval → Pp (E d) p hp) : Prop :=
  ∃ π, IsPowerOptimal μ ν π ∧ ∀ t, (γ t).law = interpolationLaw π t

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Constant speed includes constant curves and implies Wp continuity. -/
def IsWpGeodesicFrom {p : ℝ} {hp : 1 ≤ p} (μ ν : Pp X p hp) (γ : unitInterval → Pp X p hp) : Prop :=
  γ 0 = μ ∧ γ 1 = ν ∧ ∀ s t : unitInterval,
    Wp (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| * Wp μ ν

/-- In D02 specialize X to E d with d ≥ 1. K = 0 gives displacement convexity.
The same formula applies to entropy on compact spaces in D03. -/
def KConvexAlong (K : ℝ) (F : Pp X 2 (by norm_num) → EReal)
    (μ ν : Pp X 2 (by norm_num)) (γ : unitInterval → Pp X 2 (by norm_num)) : Prop :=
  IsWpGeodesicFrom μ ν γ ∧ F (γ 0) = F μ ∧ F (γ 1) = F ν ∧
    ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
      F (γ t) ≤ ((1 - (t : ℝ) : ℝ) : EReal) * F μ + ((t : ℝ) : EReal) * F ν -
        ((K / 2 * (t : ℝ) * (1 - (t : ℝ)) * Wp μ ν ^ 2 : ℝ) : EReal)

namespace Spec

def interpolatePointType := ∀ {d : ℕ}, ℝ → E d × E d → E d
def interpolationLawType := ∀ {d : ℕ},
  ProbabilityMeasure (E d × E d) → unitInterval → ProbabilityMeasure (E d)
def IsDisplacementInterpolationType := ∀ {d : ℕ} {p : ℝ} {hp : 1 ≤ p},
  Pp (E d) p hp → Pp (E d) p hp → (unitInterval → Pp (E d) p hp) → Prop
def IsWpGeodesicFromType := ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {p : ℝ} {hp : 1 ≤ p}, Pp X p hp → Pp X p hp → (unitInterval → Pp X p hp) → Prop
def KConvexAlongType := ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X],
  ℝ → (Pp X 2 (by norm_num) → EReal) → Pp X 2 (by norm_num) → Pp X 2 (by norm_num) →
    (unitInterval → Pp X 2 (by norm_num)) → Prop

end Spec
end A056.OT
