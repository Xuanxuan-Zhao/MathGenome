import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRotation

open CategoryTheory
open scoped Simplicial
universe u
namespace GeoVolumeTwo.Mot.Rotation.Rows.Expected

def push : Prop :=
  ∀ {C : SSet.{u}} [C.Quasicategory], FiniteComplete C →
    ∀ (z : Vertex C), Zero z → ∀ S : C ⟶ C, Suspension z S →
    CategoricalEquivalence S → ∀ R, CofiberRotation z R → CategoricalEquivalence R →
    ∀ q : Δ[1] ⟶ Arr C, Pushout (Named q) ↔ Invertible (q ≫ R ≫ tgt C)

def pull : Prop :=
  ∀ {C : SSet.{u}} [C.Quasicategory], FiniteComplete C →
    ∀ (z : Vertex C), Zero z → ∀ S : C ⟶ C, Suspension z S →
    CategoricalEquivalence S → ∀ F, FiberRotation z F → CategoricalEquivalence F →
    ∀ q : Δ[1] ⟶ Arr C, Pullback (Named q) ↔ Invertible (q ≫ F ≫ src C)

end GeoVolumeTwo.Mot.Rotation.Rows.Expected
