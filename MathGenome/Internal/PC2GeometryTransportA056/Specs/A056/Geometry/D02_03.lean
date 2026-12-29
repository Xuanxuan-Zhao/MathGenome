import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D02_02
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodyPolar
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory Set
open scoped Pointwise
universe u
namespace A056.Geometry.D02_03Spec

def john_position : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V) (Q : Set V) (z : V),
    IsJohnEllipsoid K Q → IsEllipsoidAt z Q →
    let n : ℝ := Module.finrank ℝ V
    let E := (fun x => x - z) '' Q
    let S := (fun x => x - z) '' (K : Set V)
    let r := ((volume (K : Set V)).toReal / (volume Q).toReal) ^ n⁻¹
    E ⊆ S ∧ S ⊆ n • E ∧ 1 ≤ r ∧ r ≤ n ∧
    ∀ a : V, (∀ x ∈ K, a + a - x ∈ K) →
      z = a ∧ S ⊆ Real.sqrt n • E ∧ r ≤ Real.sqrt n

def polar_exchange : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V), IsFullBody K →
    (∀ x ∈ K, -x ∈ K) →
    ∃ L : ConvexBody V, (L : Set V) = diamondPolar (K : Set V) ∧
      ∀ Q : Set V, (IsJohnEllipsoid K Q → IsLoewnerEllipsoid L (diamondPolar Q)) ∧
        (IsLoewnerEllipsoid K Q → IsJohnEllipsoid L (diamondPolar Q))

end A056.Geometry.D02_03Spec
