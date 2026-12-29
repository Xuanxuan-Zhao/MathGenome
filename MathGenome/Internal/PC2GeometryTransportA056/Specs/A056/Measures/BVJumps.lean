import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ReducedBorel
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ConstantDistribution

open MeasureTheory Set
namespace A056

/-- Right-continuous step representative. The support on the open domain
is precisely the jump set. The last formula uses D1_s = -ν μ. -/
def bvJumpsSpec : Prop :=
  ∀ {Ω s : Set (E 1)}, IsOpen Ω → HasLocallyFinitePerimeter Ω s →
    ∀ {μ : Measure Ω} {ν : Ω → E 1}, IsOutwardPolar s μ ν →
    μ = Measure.count.restrict μ.support ∧
    (∀ K : Set Ω, IsCompact K → (K ∩ μ.support).Finite) ∧
    reducedBoundary μ ν = Subtype.val '' μ.support ∧
    essentialBoundary Ω s = Subtype.val '' μ.support ∧
    ∃ f : E 1 → ℝ, f =ᵐ[volume.restrict Ω] characteristic s ∧
      (∀ x : Ω, ∃ l : ℝ, ∃ r : ℝ, 0 < r ∧
        (l = 0 ∨ l = 1) ∧ (f x = 0 ∨ f x = 1) ∧
        (∀ y ∈ Metric.ball x.val r, f y = if y 0 < x.val 0 then l else f x) ∧
        (x ∈ μ.support ↔ l ≠ f x) ∧
        (x ∈ μ.support → |f x - l| = 1 ∧ ν x 0 = l - f x ∧
          reducedNormal μ ν x = ν x)) ∧
      ∀ a b : ℝ, {y : E 1 | y 0 ∈ Icc a b} ⊆ Ω →
        ∃ c : ℝ, ∀ t : E 1, t 0 ∈ Ioo a b →
          f t = c - ∫ y in {y : Ω | y.val 0 ∈ Ioc a (t 0)}, ν y 0 ∂μ

end A056
