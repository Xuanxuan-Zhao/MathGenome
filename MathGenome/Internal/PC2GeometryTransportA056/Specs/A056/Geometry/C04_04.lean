import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GOffsetDerivative
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSumFacets
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Finprod

open MeasureTheory Set
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.C04_04Spec

def planes : Prop := GOffsetDerivativeSpec.offsetDerivative.{u}

def minkowski : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (P Q : ConvexBody V),
    IsPolytope (P : Set V) → IsPolytope (Q : Set V) → (interior (P : Set V)).Nonempty →
    (facetNormals P).Finite ∧
    HasDerivWithinAt (fun t : ℝ => volume.real ((P + t • Q : ConvexBody V) : Set V))
      (∑ᶠ w : facetNormals P, bodySupport Q w * volume.real (translatedFace P w w.property.1))
      (Ici 0) 0

end A056.Geometry.C04_04Spec
