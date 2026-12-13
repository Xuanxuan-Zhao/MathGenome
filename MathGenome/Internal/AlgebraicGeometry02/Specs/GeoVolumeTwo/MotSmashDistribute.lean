import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotSmashDistribute
open Mot Motivic Pointed

/-- The unit of the diagonal adjunction gives universal arrows with both
legs. Separate preservation uses image cocones, including their legs.
For either partial functor the comparison from any chosen colimit to the
image cocone is an equivalence in the cocone category. This includes
binary coproducts by taking a discrete two-point indexing set. -/
def Distributes {C : SSet.{u+1}} (F : C ⟶ C) : Prop :=
  ∀ (J : SSet.{u+1}), Small.{u} J.N → ∀ (f : J ⟶ C) c, IsColimit f c →
    ∀ d, IsColimit (f ≫ F) d →
      ∃ e, Diagram.imageCocone F f c e ∧
        Nonempty (SSet.HomotopyCategory.mk d ≅ SSet.HomotopyCategory.mk e)

def Cartesian (C : SSet.{u+1}) : Prop :=
  ∃ m : C ⊗ C ⟶ C, Adj (lift (𝟙 C) (𝟙 C)) m ∧ Separate m ∧
    ∀ x : Vertex C, Distributes (lift (SSet.const x) (𝟙 C) ≫ m) ∧
      Distributes (lift (𝟙 C) (SSet.const x) ≫ m)

def Expected.cartesian : Prop :=
  ∀ {k : Type u} [Field k] {M : Model k}, Construction M → Cartesian (H M)
end GeoVolumeTwo.MotSmashDistribute
