import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace A056.Geometry.GSectionProfileSpec

def section_profile : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (K : ConvexBody V), (interior (K : Set V)).Nonempty →
    ∀ u : V, ‖u‖ = 1 →
    let f := fun t : ℝ => (volume {x : (ℝ ∙ u)ᗮ | t • u + (x : V) ∈ K}).toReal
    let I := Ioo (-bodySupport K (-u)) (bodySupport K u)
    (∀ t ∈ I, 0 < f t) ∧ ContinuousOn f I ∧
    Integrable f ∧ Integrable (fun t => t * f t) ∧
    (∫ t, f t) = (volume (K : Set V)).toReal ∧
    ∃ h : 0 < volume (K : Set V),
      ⟪volumeCentroid K h, u⟫ = (volume (K : Set V)).toReal⁻¹ * ∫ t, t * f t

end A056.Geometry.GSectionProfileSpec
