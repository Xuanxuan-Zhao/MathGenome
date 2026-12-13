import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgTransitivity
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgRegularPresentation

open CategoryTheory DerivedFormalization.Affine
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DgCotangent
open Specs.DerivedFormalization.Affine.CotangentComplex
open private represented from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor

universe u v
namespace Specs.GeoVolumeTwo.DAG04

/-- Compare the derived images of the actual scalar-extended differential
modules. Every algebra lift over the augmentation gives the same map. -/
def independence : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B : CDGA.{u,v} k} (f : A ⟶ B),
    Nonempty (SemifreeResolution f) ∧
    ∃ C : ComparisonSystem (signedTensor k) f (laws B),
      ∀ R S : SemifreeResolution f,
      ∃ i : represented (cotangent R) ≅ represented (cotangent S),
        ∀ g : Lift (model R) (model S), i.hom = localizedComparison (laws B) (C.map g)

/-- DAG04. The triangle compares its vertices with arbitrary resolutions.
Base change uses the roof through the resolving algebra, and the local
presentation restricts the same complex to a cover of the quotient. -/
def cotangentComplex : Prop :=
  independence.{u,v} ∧
  DgCotangent.coherence.{u,v} ∧
  DgTransitivity.transitivity.{u,v} ∧
  DgCotensor.derived.{u,v} ∧
  DgCotensor.ordinary.{u,v} ∧
  DgCotensor.flat.{u,v} ∧
  DgRegularPresentation.presentation.{u,v}

end Specs.GeoVolumeTwo.DAG04
