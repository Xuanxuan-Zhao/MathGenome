import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedProducts

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
universe u
namespace GeoVolumeTwo.Mot.Based.Expected
open MappingCore

def loopRemoval : Prop :=
  ∀ {C J K B W S : SSet.{u+1}}, C.Quasicategory → HasSmallColimits.{u+1,u} C →
  ∀ (i : J ⟶ K), Small.{u} J.N → Small.{u} K.N →
  ∀ (f : K ⟶ C) (z : Vertex C), Initial z → Terminal z →
  ∀ (o : 𝟙_ SSet ⟶ B) (l : Δ[1] ⊗ J ⟶ B) (uK : K ⟶ W) (m : B ⟶ W),
    IsPushout (toUnit J) (atEnd 1 J) o l →
    IsPushout i (atEnd 0 J ≫ l) uK m →
  ∀ (α : J ⟶ Mapping Δ[1] C), α ≫ evalAt C 1 0 = i ≫ f →
    α ≫ evalAt C 1 1 = SSet.const z →
  ∀ (D : W ⟶ C), uK ≫ D = f → o ≫ m ≫ D = SSet.const z →
    l ≫ m ≫ D = uncurry α →
  ∀ (x : Vertex C) (c : Vertex (cocones D)), IsColimit D c → apex D c = x →
  ∀ (e : J ⟶ Mapping Δ[1] C), e ≫ evalAt C 1 0 = i ≫ f →
    e ≫ evalAt C 1 1 = i ≫ f →
  ∀ (w : J ⟶ Mapping Δ[2] C), w ≫ edgeRestriction C 2 = α →
    w ≫ edgeRestriction C 1 = e →
  ∀ (b : K ⟶ S) (r : Δ[1] ⊗ J ⟶ S),
    IsPushout (snd (∂Δ[1] : SSet) J ≫ i) (∂Δ[1].ι ▷ J) b r →
  ∀ (g : S ⟶ C), b ≫ g = f → r ≫ g = uncurry e →
    ∃ h, IsColimit g h ∧ apex g h = x
end GeoVolumeTwo.Mot.Based.Expected
