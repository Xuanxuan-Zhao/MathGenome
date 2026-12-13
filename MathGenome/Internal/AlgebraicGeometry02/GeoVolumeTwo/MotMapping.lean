import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMapping
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingEnriched
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingExistence
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCopowers

/-!
# Mapping spaces and diagrams of spaces

The universal comparison maps into the space of coherent transformations.
For a constant diagram we identify this target with a simplicial exponential.
-/

open CategoryTheory
universe u

namespace GeoVolumeTwo.MotMapping
open GeoVolumeTwo.Mot

theorem spaces : Diagram.Expected.spaces.{u} :=
  MotMappingCore.spaces

theorem homSpaces : Diagram.Expected.homSpaces.{u} :=
  MotMappingEnriched.homSpaces

theorem exponentials : Diagram.Expected.exponentials.{u} :=
  MotMappingCore.exponentials

theorem pointwiseIso : Diagram.Expected.pointwiseIso.{u} :=
  MotMappingCore.pointwiseIso

theorem diagramMaps : Diagram.Expected.diagramMaps.{u} :=
  MotMappingCore.diagramMaps

theorem completeSpaces : Diagram.Expected.completeSpaces.{u} :=
  MotMappingExistence.completeSpaces

theorem pointwise : Diagram.Expected.pointwise.{u} :=
  MotMappingPointwise.pointwise

theorem copowers : Diagram.Expected.copowers.{u} :=
  MotMappingCopowers.copowers

theorem pullbacks : Diagram.Expected.pullbacks.{u} :=
  MotMappingCore.pullbacks

theorem universalMaps : Diagram.Expected.universalMaps.{u} :=
  MappingUniversal.universalMaps

/-- Apply the colimit comparison to the constant diagram at `x`. The diagonal
at `y` is the constant diagram at `y`, so currying identifies the target
with the space of maps from the indexing space to the endpoint fiber. -/
theorem tensorOfUniversal (h : Diagram.Expected.universalMaps.{u}) :
    Diagram.Expected.tensorMaps.{u} := by
  intro C A _ _ x y c hc
  obtain ⟨e, _, he, _⟩ := (h (SSet.const (X := A) x) y).1 c hc
  have iso : mappingSpace (Named (SSet.const (X := A) x)) ((diagonal A C).app _ y) ≅
      Mapping A (mappingSpace x y) := by
    rw [MotMappingCore.diagonalNamed]
    exact MotMappingCore.constantMaps A x y
  exact ⟨e ≫ iso.hom, MotMappingCore.weakPostIso he iso⟩

theorem tensorMaps : Diagram.Expected.tensorMaps.{u} :=
  tensorOfUniversal universalMaps

end GeoVolumeTwo.MotMapping
