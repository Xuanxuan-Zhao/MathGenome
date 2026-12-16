import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Process
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Kernel.CondDistrib

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ShiftLimits.OrbitConditionalSpec

noncomputable section

local instance : MeasurableSpace (ProbabilityMeasure Circle) :=
  borel (ProbabilityMeasure Circle)

/-- Coding a Markov kernel's value as a probability measure equips the conditional law
with the topology of weak convergence. -/
noncomputable def conditionalLaw {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → Circle) (Y : Ω → B) (ω : Ω) :
    ProbabilityMeasure Circle :=
  ⟨condDistrib X Y μ (Y ω), inferInstance⟩

/-- Convergence in probability for the weak topology, using the Lévy–Prokhorov metric. -/
def WeakTendstoInProbability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Kj : ℕ → Ω → ProbabilityMeasure Circle) (K : Ω → ProbabilityMeasure Circle) : Prop :=
  TendstoInMeasure μ (fun j ω => LevyProkhorov.ofMeasure (Kj j ω)) atTop
    (fun ω => LevyProkhorov.ofMeasure (K ω))

def orbitConditionalStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Circle) (Y : ℕ → Ω → Circle)
    (ν : ProbabilityMeasure Circle) (K : Ω → ProbabilityMeasure Circle),
    Measurable X → (∀ j, Measurable (Y j)) → (∀ j, (Set.range (Y j)).Finite) →
    Measurable K → (∀ᵐ ω ∂μ, K ω ∈ Set.range (fun v => ProcessSpec.rotateLaw v ν)) →
    WeakTendstoInProbability μ (fun j ω => ProcessSpec.rotateLaw (Y j ω) ν) K →
    WeakTendstoInProbability μ (fun j => conditionalLaw μ X (Y j)) K →
    (∀ᵐ ω ∂μ, conditionalLaw μ X K ω = K ω)

end

end ShiftLimits.OrbitConditionalSpec
