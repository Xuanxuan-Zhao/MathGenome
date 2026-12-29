import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C04_01

open MeasureTheory
namespace A056.OT.Spec

def closedTransport {X Z : Type*} [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (i : X → Z) (s : Set Z) (p : ℝ) (hp : 1 ≤ p) : Prop :=
  IsClosed {ρ : ProbabilityMeasure Z | ρ.toMeasure s = 1} ∧
  ∃ F : Pp X p hp → Pp Z p hp,
    (∀ μ, (F μ).law = μ.law.map i) ∧
    Function.Injective F ∧
    Set.range F = {ρ | ρ.law.toMeasure s = 1} ∧
    (∀ μ ν, Wp (F μ) (F ν) = Wp μ ν) ∧
    ∃ g : Z → X, Measurable g ∧ Function.LeftInverse g i ∧
      ∀ μ ν : Pp X p hp,
        (∀ π ∈ couplings μ.law ν.law,
          π.map (Prod.map i i) ∈ couplings (F μ).law (F ν).law ∧
          ∀ c : Z × Z → EReal, Measurable c →
            planCost c (π.map (Prod.map i i)) = planCost (c ∘ Prod.map i i) π) ∧
        (∀ γ ∈ couplings (F μ).law (F ν).law,
          γ.map (Prod.map g g) ∈ couplings μ.law ν.law ∧
          (γ.map (Prod.map g g)).map (Prod.map i i) = γ)

def wpEmbedding : Prop :=
  ∀ {X Z : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Z] [CompleteSpace Z] [TopologicalSpace.SeparableSpace Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]
    {i : X → Z}, Isometry i → ∀ (p : ℝ) (hp : 1 ≤ p),
    IsClosed (Set.range i) ∧ closedTransport i (Set.range i) p hp

def wpClosedSubset : Prop :=
  ∀ {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [TopologicalSpace.SeparableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (s : Set Z), IsClosed s → s.Nonempty →
    ∀ (p : ℝ) (hp : 1 ≤ p), closedTransport (Subtype.val : s → Z) s p hp

def wpInterval : Prop :=
  ∀ (a b : ℝ), a ≤ b →
    (∀ μ : ProbabilityMeasure (Set.Icc a b), HasFiniteMoment 2 μ) ∧
    closedTransport (Subtype.val : Set.Icc a b → ℝ) (Set.Icc a b) 2 (by norm_num)

end A056.OT.Spec
