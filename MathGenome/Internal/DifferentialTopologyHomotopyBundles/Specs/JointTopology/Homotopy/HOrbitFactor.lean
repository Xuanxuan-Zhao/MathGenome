import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.SmallObject.IsCardinalForSmallObjectArgument

noncomputable section
open CategoryTheory MorphismProperty
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial.Factor
variable {G : Type u} [Group G] {C : Type (u+1)} [Category.{u} C]

def boundaries (n : ℕ) : CategoryTheory.Arrow SSet.{u} :=
  CategoryTheory.Arrow.mk (SSet.boundary n).ι

def horns (k : Σ n : ℕ, Fin (n+2)) : CategoryTheory.Arrow SSet.{u} :=
  CategoryTheory.Arrow.mk (SSet.horn (k.1+1) k.2).ι

variable {ι : Type} (a : ι → CategoryTheory.Arrow SSet.{u})
  (T : Orbit G → SSet.{u} ⥤ C) (E : Orbit G → C ⥤ SSet.{u})

def generators : MorphismProperty C :=
  ofHoms (fun k : Orbit G × ι => (T k.1).map (a k.2).hom)

def conclusion : Prop :=
  let I := generators a T
  Nonempty (FunctorialFactorizationData
    ((coproducts.{u} I).pushouts.transfiniteCompositionsOfShape ℕ) I.rlp) ∧
  ∀ {X Y : C} (p : X ⟶ Y), I.rlp p ↔
    ∀ (A : Orbit G) (k : ι), HasLiftingProperty (a k).hom ((E A).map p)

def both (G : Type u) [Group G] : Prop :=
  conclusion a (diagramTensor (G := G)) evaluation ∧
  conclusion a (orbitTensor (G := G)) (fun A => Spec.Phi G ⋙ evaluation A)

def statement : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], both boundaries G ∧ both horns G

end JointTopology.Homotopy.Equivariant.Simplicial.Factor
