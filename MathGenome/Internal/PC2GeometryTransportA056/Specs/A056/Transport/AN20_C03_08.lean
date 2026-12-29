import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTQuantile

open MeasureTheory Set A056.OT
namespace A056.Transport

/-- AN-20, Theorem 1.3.8. The function g supplies arbitrary Borel values
on the two endpoint level sets of the source distribution function. -/
def MonotoneRearrangementSpec : Prop :=
  ∀ {p : ℝ} (hp : 1 ≤ p) (μ ν : Pp ℝ p hp),
    ∃ π : ProbabilityMeasure (ℝ × ℝ),
      (π : Measure (ℝ × ℝ)) =
        uniform01.map (fun u => (quantile μ.law u, quantile ν.law u)) ∧
      IsPowerOptimal μ ν π ∧
      (1 < p → ∀ ρ, IsPowerOptimal μ ν ρ → ρ = π) ∧
      (NullSingletonClass (μ.law : Measure ℝ) →
        ∀ g : ℝ → ℝ, Measurable g →
          let T := fun x => if cdf μ.law x ∈ Ioo (0 : ℝ) 1
            then quantile ν.law (cdf μ.law x) else g x
          IsTransportMap μ.law ν.law T ∧
          (μ.law : Measure ℝ).map (fun x => (x, T x)) = (π : Measure (ℝ × ℝ)))

end A056.Transport
