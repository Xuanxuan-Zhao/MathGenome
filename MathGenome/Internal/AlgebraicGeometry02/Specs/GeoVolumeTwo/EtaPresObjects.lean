import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFiniteSite

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo.Etale
universe u w
namespace Specs.GeoVolumeTwo.EtaPresObjects

def affineChange : Prop :=
  ∀ {X Y : Scheme.{u}} (p : X ⟶ Y) [IsAffineHom p] (U : Y.Etale),
    IsAffine U.left → IsAffine ((change p).obj U).left

def descendFamily : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c →
    ∀ (J : Type w) [Finite J] (U : J → c.pt.Etale),
      (∀ j, IsAffine (U j).left) → (∀ j, qcqs _ (U j)) →
      ∃ (i : I) (V : J → (D.obj i).Etale), ∀ j,
        IsAffine (V j).left ∧ qcqs _ (V j) ∧
        Nonempty ((change (c.π.app i)).obj (V j) ≅ U j)

end Specs.GeoVolumeTwo.EtaPresObjects
