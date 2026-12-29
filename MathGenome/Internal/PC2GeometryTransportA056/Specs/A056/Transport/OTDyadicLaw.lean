import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMeshLaws
import Mathlib.Topology.UnitInterval

open MeasureTheory
namespace A056.OT.Spec

/-- AN-20, 2.2.3. Any countable set of times containing both endpoints, including the dyadics. -/
def dyadicLaw : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p},
    1 < p → ∀ μ : unitInterval → Pp X p hp,
    (∀ s t : unitInterval, Wp (μ s) (μ t) =
      |(s : ℝ) - (t : ℝ)| * Wp (μ 0) (μ 1)) →
    ∀ (S : Set unitInterval) [Countable ↥S] (h₀ : 0 ∈ S) (h₁ : 1 ∈ S),
    ∃ γ : ProbabilityMeasure (↥S → X),
      (∀ i : ↥S, γ.map (fun x => x i) = (μ i.val).law) ∧
      IsPowerOptimal (μ 0) (μ 1) (γ.map (fun x => (x ⟨0,h₀⟩, x ⟨1,h₁⟩))) ∧
      ∀ᵐ x ∂γ.toMeasure, ∀ i j : ↥S, dist (x i) (x j) =
        |(i.val : ℝ) - (j.val : ℝ)| * dist (x ⟨0,h₀⟩) (x ⟨1,h₁⟩)

end A056.OT.Spec
