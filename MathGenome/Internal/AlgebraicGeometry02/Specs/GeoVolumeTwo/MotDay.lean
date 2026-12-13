import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayOperations

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Day
open GeoVolumeTwo.MotYonedaFree.Transport

namespace Expected

/-- X presents the small source in the universe used for space-valued
presheaves. Both monoidal diagrams and the targets may live higher up.
The strong Yoneda map identifies products of representables and the unit. -/
def convolution : Prop :=
  ∀ (X : SSet.{u+1}) [X.Quasicategory], Small.{u} X.N →
  ∀ (F : SymmetricMonoidal.{max (u+1) v})
    (e : SSet.uliftFunctor.{v,u+1}.obj X ⟶ value F.val 1), CategoricalEquivalence e →
  ∃ (y : X ⟶ Yoneda.presheaves X), Yoneda.represents y ∧ Yoneda.fullyFaithful y ∧
    Yoneda.dense.{u,u+1} y ∧
  ∃ (G : SymmetricMonoidal.{max (u+1) v})
    (q : SSet.uliftFunctor.{v,u+1}.obj (Yoneda.presheaves X) ⟶ value G.val 1)
    (j : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1),
    CategoricalEquivalence q ∧ component (F := F) (G := G) j f ∧
    NaturallyEquivalent (e ≫ f) (SSet.uliftFunctor.{v,u+1}.map y ≫ q) ∧
    HasSmallColimits.{max (u+1) v,u} (value G.val 1) ∧ Compatible.{u,_} G ∧
    Universal.{u,_} (F := F) (G := G) j

end Expected
end GeoVolumeTwo.Mot.Day
