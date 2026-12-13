import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedProducts

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Expected
open Motivic MappingCore

def spanExpansion : Prop :=
  ∀ {C J K : SSet.{u+1}} [C.Quasicategory], HasSmallColimits.{u+1,u} C →
    Small.{u} J.N → Small.{u} K.N →
    ∀ (i : J ⟶ K) (f : K ⟶ C)
      (c : Vertex (cocones (i ≫ f))) (d : Vertex (cocones f))
      (a b : Vertex C) (v : Vertex (Mapping Δ[1] C)) (w : J ⟶ Mapping Δ[2] C),
    IsColimit _ c → IsColimit _ d → apex _ c = a → apex _ d = b →
    (evalAt C 1 0).app _ v = a → (evalAt C 1 1).app _ v = b →
    w ≫ edgeRestriction C 2 = legs _ c →
    w ≫ edgeRestriction C 0 = SSet.const v →
    w ≫ edgeRestriction C 1 = i ≫ legs _ d →
    ∀ (z : Vertex C) (s : Span ⟶ C) (h : Vertex (cocones s)) (x : Vertex C),
    Initial z → Terminal z → Named (branch 2 (by decide) ≫ s) = v →
    (evalAt C 1 1).app _ (Named (branch 1 (by decide) ≫ s)) = z →
    IsColimit s h → apex s h = x →
    ∀ α : J ⟶ Mapping Δ[1] C, α ≫ evalAt C 1 0 = i ≫ f →
    α ≫ evalAt C 1 1 = SSet.const z →
    ∃ (B W : SSet.{u+1}) (o : 𝟙_ SSet ⟶ B) (l : Δ[1] ⊗ J ⟶ B)
      (uK : K ⟶ W) (m : B ⟶ W) (D : W ⟶ C),
      IsPushout (toUnit J) (atEnd 1 J) o l ∧ IsPushout i (atEnd 0 J ≫ l) uK m ∧
      uK ≫ D = f ∧ o ≫ m ≫ D = SSet.const z ∧ l ≫ m ≫ D = uncurry α ∧
      ∃ e, IsColimit D e ∧ apex D e = x
end GeoVolumeTwo.Mot.Based.Expected
