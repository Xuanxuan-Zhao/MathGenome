import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotLocal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotGerms
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFiltered
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingPointwise

open CategoryTheory MonoidalClosed
noncomputable section
universe u
namespace GeoVolumeTwo.MotCoherentGenerators
open Mot MotSite Mot.Motivic

def Expected.generators : Prop :=
  ∀ (k : Type u) [Field k] (M : Model k) (X : Site k) (x : (obj X).left),
    let J := (nerve (MotGerms.Neighborhood x)).op
    ∀ Q : Mapping J Spaces.{u} ⟶ Spaces.{u}, Mot.Filtered.ColimitFunctor J _ Q →
    let G : P k ⟶ Spaces.{u} :=
      (pre (SSet.opFunctor.map (nerveMap (MotGerms.forgetN x)))).app Spaces.{u} ≫ Q
    (∀ (f : Motivic.Void ⟶ B k) (d : Vertex (cocones f)), EmptyValue d →
      ∃ e, MappingPointwise.imageCocone (M.j ≫ G) f d e ∧ IsColimit (f ≫ M.j ≫ G) e) ∧
    (∀ (f : Span ⟶ B k) (d : Vertex (cocones f)), Square d →
      ∃ e, MappingPointwise.imageCocone (M.j ≫ G) f d e ∧ IsColimit (f ≫ M.j ≫ G) e)

end GeoVolumeTwo.MotCoherentGenerators
