import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open MeasureTheory
universe u v
namespace A056.Geometry.GPolyVolumeInductionSpec

def volumePolynomial : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ι : Type v} [Fintype ι] (P : ι → ConvexBody V),
    (∀ i, IsPolytope (P i : Set V)) →
    ∃ p : MvPolynomial ι ℝ, p.IsHomogeneous (Module.finrank ℝ V) ∧
      ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) →
        volume.real ((∑ i, t i • P i : ConvexBody V) : Set V) = MvPolynomial.eval t p

end A056.Geometry.GPolyVolumeInductionSpec
