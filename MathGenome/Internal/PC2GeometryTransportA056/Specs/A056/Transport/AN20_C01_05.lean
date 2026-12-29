import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanData
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

open MeasureTheory
namespace A056.OT.Spec

/-- AN-20, Lemma 1.1.5. Conditional independence is expressed on all Borel
rectangles using the regular conditional laws of the input couplings. -/
def gluing : Prop :=
  ∀ {X Y Z : Type*}
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace Z] [CompleteSpace Z] [TopologicalSpace.SeparableSpace Z] [Nonempty Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {η : ProbabilityMeasure Z}
    {p : ProbabilityMeasure (X × Y)} {q : ProbabilityMeasure (Y × Z)},
    p ∈ couplings μ ν → q ∈ couplings ν η →
    ∃ γ : ProbabilityMeasure (X × Y × Z),
      γ.map (fun t => (t.1, t.2.1)) = p ∧ γ.map Prod.snd = q ∧
      ∀ (A : Set X) (B : Set Y) (C : Set Z),
        MeasurableSet A → MeasurableSet B → MeasurableSet C →
        γ.toMeasure (A ×ˢ B ×ˢ C) =
          ∫⁻ y in B, (p.toMeasure.map Prod.swap).condKernel y A *
            q.toMeasure.condKernel y C ∂ν.toMeasure

end A056.OT.Spec
