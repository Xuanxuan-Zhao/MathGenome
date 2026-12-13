import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingCore

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.MappingCopowers
open MappingCore
def objectSpace (x : Vertex Spaces.{u}) : SSet.{u} := (x.ob 0).val
namespace Expected
def copowers : Prop :=
  ∀ (K : SSet.{u+1}), Small.{u} K.N → ∀ (A : Space.{u}) (F : Vertex (Mapping K Spaces.{u})),
    ∃ c, IsColimit (SSet.const (X := SSet.uliftFunctor.{u+1,u}.obj A.val) F) c ∧
      ∀ k : Vertex K, ∃ e : objectSpace ((evaluate _ k).app _ c.val.1) ⟶
        A.val ⊗ objectSpace ((evaluate _ k).app _ F), WeakEquivalence e

end Expected
end GeoVolumeTwo.Mot.MappingCopowers
