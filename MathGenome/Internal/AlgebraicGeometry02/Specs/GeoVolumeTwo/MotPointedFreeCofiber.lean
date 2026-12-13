import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedProducts

open CategoryTheory MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Expected
open Motivic

def freeCofiber : Prop :=
  ∀ {H : SSet.{u+1}} [H.Quasicategory] (y : Vertex H), Terminal y →
    ∀ (F : H ⟶ Under y), Adj F (forget y) →
    ∀ (x z : Vertex (Under y)), Initial z → Terminal z →
    ∃ (s : Span ⟶ Under y) (c : Vertex (cocones s)),
      Named (branch 2 (by decide) ≫ s) = ((ihom Δ[1]).map F).app _ x.val.2 ∧
      (evalAt (Under y) 1 1).app _ (Named (branch 1 (by decide) ≫ s)) = z ∧
      IsColimit s c ∧ apex s c = x

end GeoVolumeTwo.Mot.Based.Expected
