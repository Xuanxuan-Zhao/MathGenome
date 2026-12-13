import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingCore

open CategoryTheory
open scoped Simplicial
universe u
namespace GeoVolumeTwo.Mot.MappingEnriched.Expected

def homSpaces : Prop :=
  ∀ x y : Vertex Spaces.{u}, (mappingSpace x y).KanComplex ∧
    ∃ e : mappingSpace x y ⟶ SSet.uliftFunctor.{u+1,u}.obj
      (Mapping (x.ob 0).val (y.ob 0).val), WeakEquivalence e

end GeoVolumeTwo.Mot.MappingEnriched.Expected
