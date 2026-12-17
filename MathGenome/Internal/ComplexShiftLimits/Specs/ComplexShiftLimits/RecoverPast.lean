import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.KernelEntropy

open MeasureTheory
open ShiftLimits.ProcessSpec (Path ProcessLaw Stationary)
open ComplexShiftLimits.EntropySpec

namespace ComplexShiftLimits.RecoverPast.Specs

/-- The pushforward of the one-site law by a finite quantization is recoverable
using the past of that same quantization. -/
def FinitePast : Prop :=
  ∀ {A E B : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K → ∀ (b : E → B), Measurable b →
      ∀ j : ℤ, Measurable[observedField (μ : Measure _) (fun x i => b (x i).2) {i | i < j}]
        (fun x => (K x j).map b)

/-- The one-site law is measurable from the strict observed past. -/
def SitePast : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K → ∀ j : ℤ,
      Measurable[observedField (μ : Measure _) (fun x i => (x i).2) {i | i < j}]
        (fun x => K x j)

/-- A stationary zero-entropy process recovers its current symbol from its
own strict past, with completion under its law. -/
def ZeroEntropyPast : Prop :=
  ∀ {D : Type*} [MeasurableSpace D] (ν : ProcessLaw D), Stationary ν →
    processEntropy ν = 0 → ∀ j : ℤ,
      Measurable[observedField (ν : Measure (Path D)) (id : Path D → Path D) {i | i < j}] (fun x => x j)

/-- The entire kernel path belongs to both remote fields of the observations. -/
def RemoteFields : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K →
      kernelField (μ : Measure _) K ≤ remotePast (μ : Measure _) (fun x i => (x i).2) ∧
      kernelField (μ : Measure _) K ≤ remoteFuture (μ : Measure _) (fun x i => (x i).2)

end ComplexShiftLimits.RecoverPast.Specs
