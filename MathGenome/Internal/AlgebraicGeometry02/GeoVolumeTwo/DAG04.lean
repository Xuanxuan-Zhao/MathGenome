import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DAG04
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgCotangent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgTransitivity
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgCotensor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgRegularPresentation

open Specs.GeoVolumeTwo.DgCotangent

universe u v
namespace GeoVolumeTwo.DAG04

theorem independence : Specs.GeoVolumeTwo.DAG04.independence.{u,v} := by
  intro k _ _ A B f
  obtain ⟨C⟩ := DgCotangent.comparison f
  refine ⟨DgResolution.resolutionExists f, C, ?_⟩
  intro R S
  exact ⟨C.derivedIso (model R) (model S),
    (DgCotangent.coherence C).1 (model R) (model S)⟩

theorem cotangentComplex : Specs.GeoVolumeTwo.DAG04.cotangentComplex.{u,v} :=
  ⟨independence, DgCotangent.coherence, DgTransitivity.transitivity,
    DgCotensor.derived, DgCotensor.ordinary, DgCotensor.flat,
    DgRegularPresentation.presentation⟩

end GeoVolumeTwo.DAG04
