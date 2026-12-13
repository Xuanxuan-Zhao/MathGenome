import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA08
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaBasis

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Continuity
universe u v w
namespace Specs.GeoVolumeTwo.EtaAffineGlue

def result : Prop :=
  ∀ {U : Scheme.{u}} {I : Type u} [Category.{u} I]
    (V : I → U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) (L : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    (f : ∀ {i j : I}, (j ⟶ i) → (V i ⟶ V j)) (l : ∀ i, V i ⟶ L)
    (h : ∀ X : U.AffineEtale, Universal (J := I)
      (fun i => (V i).obj (op ((Scheme.AffineEtale.Spec U).obj X)))
      (fun {_ _} r => (f r).app (op ((Scheme.AffineEtale.Spec U).obj X))) (fun i => (l i).app (op ((Scheme.AffineEtale.Spec U).obj X)))),
    ∃ (P : Iᵒᵖ ⥤ AbSheaf U) (t : Cocone P)
      (e : ∀ i, P.obj (op i) ≅ (presheafToSheaf U.smallEtaleTopology AddCommGrpCat.{u}).obj (V i))
      (b : t.pt ≅ (presheafToSheaf U.smallEtaleTopology AddCommGrpCat.{u}).obj L),
      Nonempty (IsColimit t) ∧
      (∀ {i j} (r : j ⟶ i), (e i).hom ≫ (presheafToSheaf _ _).map (f r) =
        P.map r.op ≫ (e j).hom) ∧
      ∀ i, (e i).hom ≫ (presheafToSheaf _ _).map (l i) = t.ι.app (op i) ≫ b.hom

def paste : Prop :=
  ∀ {C : Type w} [Category.{v} C] {A B X Y L M : C}
    {a : A ⟶ B} {b : X ⟶ Y} {f : L ⟶ M}
    {e : A ≅ X} {z : B ≅ Y} {i : X ≅ L} {j : Y ≅ M}
    (h : e.hom ≫ b = a ≫ z.hom) (k : b ≫ j.hom = i.hom ≫ f),
    (e ≪≫ i).hom ≫ f = a ≫ (z ≪≫ j).hom
end Specs.GeoVolumeTwo.EtaAffineGlue
