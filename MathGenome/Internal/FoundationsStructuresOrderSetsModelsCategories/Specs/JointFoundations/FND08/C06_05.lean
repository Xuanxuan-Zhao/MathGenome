import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Topoi
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Sheafify

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf

namespace Specs.JointFoundations.FND08
universe u

def spaceSheafTopos : Prop :=
  ∀ X : TopCat.{u}, IsGrothendieckTopos.{u} (X.Sheaf (Type u))

/-- Objects of the costructured arrow category are V with an arrow
op (f⁻¹ V) ⟶ op U, i.e. U ≤ f⁻¹ V. Its projection to opposite opens
orders V by reverse inclusion and the diagram maps are restrictions. -/
def continuousGeometricMorphism : Prop :=
  ∀ {X Y : TopCat.{u}} (f : X ⟶ Y),
    let D := TopCat.Sheaf.pushforward (Type u) f
    let P := TopCat.Presheaf.pullback (Type u) f
    let J := Opens.grothendieckTopology X
    let L := TopCat.Sheaf.forget (Type u) Y ⋙ P ⋙ presheafToSheaf J (Type u)
    (∃ g : GeometricMorphism (X.Sheaf (Type u)) (Y.Sheaf (Type u)),
      g.1 = L ∧ g.2.1 = D) ∧
    (∀ G : X.Sheaf (Type u), (D.obj G).obj = (Opens.map f).op ⋙ G.obj) ∧
    (∀ (F : Y.Sheaf (Type u)) (U : Opens X),
      Nonempty (((P.obj F.obj).obj (op U)) ≅
        colimit (CostructuredArrow.proj (Opens.map f).op (op U) ⋙ F.obj))) ∧
    ∀ (F : Y.Sheaf (Type u)) (x : X),
      IsIso (stalkPullbackHom (Type u) f F.obj x ≫
        (stalkFunctor (Type u) x).map (CategoryTheory.toSheafify J (P.obj F.obj)) :
          stalk F.obj (f x) ⟶ stalk (L.obj F).obj x)

end Specs.JointFoundations.FND08
