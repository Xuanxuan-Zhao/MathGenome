import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData

open MeasureTheory
namespace A056

def reducedBorelSpec : Prop :=
  ∀ {n : ℕ} {Ω s : Set (E n)}, IsOpen Ω → HasLocallyFinitePerimeter Ω s →
    ∀ {μ : Measure Ω} {ν : Ω → E n}, IsOutwardPolar s μ ν →
      MeasurableSet (reducedBoundary μ ν) ∧ Measurable (reducedNormal μ ν) ∧
      (∀ ν' : Ω → E n, IsOutwardPolar s μ ν' →
        reducedBoundary μ ν = reducedBoundary μ ν' ∧ reducedNormal μ ν = reducedNormal μ ν') ∧
      HasLocallyFinitePerimeter Ω (Ω \ s) ∧ IsOutwardPolar (Ω \ s) μ (-ν) ∧
      ∀ x : Ω, x ∈ μ.support → ∀ r : ℝ, 0 < r → Metric.ball x.val r ⊆ Ω →
        0 < euclideanVolume n (s ∩ Metric.ball x.val r) ∧
        0 < euclideanVolume n (Metric.ball x.val r \ s)

end A056
