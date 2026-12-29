import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanData
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory
noncomputable section
namespace A056.OT
universe u

/- AN-20 uses the given complete metric on a nonempty separable space and
its Borel σ-algebra. The formulas themselves need fewer instances. -/
variable {X : Type u} [MetricSpace X] [MeasurableSpace X]

def HasFiniteMoment (p : ℝ) (μ : ProbabilityMeasure X) : Prop :=
  ∃ o : X, Integrable (fun x => dist o x ^ p) (μ : Measure X)

/-- Separate carrier for the Wasserstein metric. Narrow convergence is
expressed on the underlying probabilities. Use p = 2 also in Chapter 3. -/
def Pp (X : Type u) [MetricSpace X] [MeasurableSpace X] (p : ℝ) (_hp : 1 ≤ p) :=
  {μ : ProbabilityMeasure X // HasFiniteMoment p μ}

variable {p : ℝ} {hp : 1 ≤ p}

def Pp.law (μ : Pp X p hp) : ProbabilityMeasure X := μ.1

def powerCost (p : ℝ) (z : X × X) : EReal := ((dist z.1 z.2 ^ p : ℝ) : EReal)

/-- On couplings of these laws the real integral is finite (OTMoments).
Index by the subtype to avoid an empty inner infimum in ℝ. -/
def Wp (μ ν : Pp X p hp) : ℝ :=
  ⨅ π : ↥(couplings μ.law ν.law),
    (∫ z, dist z.1 z.2 ^ p ∂(π.val : Measure (X × X))) ^ (1 / p)

def IsPowerOptimal (μ ν : Pp X p hp) (π : ProbabilityMeasure (X × X)) : Prop :=
  IsOptimalPlan (powerCost p) μ.law ν.law π

namespace Spec

def momentType := ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X],
  ℝ → ProbabilityMeasure X → Prop

def carrierType := ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] (p : ℝ),
  1 ≤ p → Type u

def lawType := ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] {p : ℝ} {hp : 1 ≤ p},
  Pp X p hp → ProbabilityMeasure X

def powerCostType := ∀ {X : Type u} [MetricSpace X], ℝ → X × X → EReal

def wpType := ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] {p : ℝ} {hp : 1 ≤ p},
  Pp X p hp → Pp X p hp → ℝ

def powerOptimalType := ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] {p : ℝ} {hp : 1 ≤ p},
  Pp X p hp → Pp X p hp → ProbabilityMeasure (X × X) → Prop

end Spec
end A056.OT
