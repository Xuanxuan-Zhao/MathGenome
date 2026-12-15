import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSequenceClasses

/-! Surjectivity of the canonical map from the ray boundary to the sequence boundary. -/

namespace Geo05.SequenceSurjectionSpec

open SegmentSpec (Geodesic GeodesicRay)
open HSlimSpec (ProductInequality)
open HMixedProductsSpec (GromovSequence MixedProductsDiverge)
open RayClassSpec (RayBoundary rayClass)
open SequenceClassSpec (SequenceBoundary sequenceClass raySamples)

universe u

/-- Every Gromov sequence has a ray representative based at its origin. -/
def gromovSequence_has_ray : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] {o : X} {κ : ℝ},
    Geodesic X → ProductInequality o κ → ∀ a : GromovSequence o,
      ∃ r : GeodesicRay o, MixedProductsDiverge o a.val (raySamples r)

/-- The class of the integer samples of a ray gives the canonical boundary bijection. -/
def rayBoundary_bijection : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] {o : X} {κ : ℝ},
    Geodesic X → ProductInequality o κ →
      ∃ f : RayBoundary o → SequenceBoundary o, Function.Bijective f ∧
        ∀ (r : GeodesicRay o) (a : GromovSequence o), raySamples r = a.val →
          f (rayClass r) = sequenceClass a

end Geo05.SequenceSurjectionSpec
