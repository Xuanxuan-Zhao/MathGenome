import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaRelativePull
open CategoryTheory Limits AlgebraicGeometry Opposite DerivedCategory.Plus
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.Continuity GeoVolumeTwo.FiniteSite
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
open GeoVolumeTwo.Etale.RelativePull
namespace Specs.GeoVolumeTwo.EtaRelativePointwise
def result : Prop :=
  ∀ (c : continuousChange.{u}) (s : Derived.System AddCommGrpCat.{u} c) (n : ℕ)
    {T U : Scheme.{u}} (g : T ⟶ U) [QuasiCompact g] [QuasiSeparated g]
    (F : AbSheaf T)
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≥ ·)]
    (D : I ⥤ Scheme.{u}) [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    (d : Cone D), IsLimit d → ∀ (a : ∀ i, D.obj i ⟶ T)
      [∀ i, QuasiCompact (a i)] [∀ i, QuasiSeparated (a i)] (m : d.pt ⟶ T)
    (tr : ∀ {i j} (r : i ⟶ j), D.map r ≫ a j = a i)
    (leg : ∀ i, d.π.app i ≫ a i = m) (P : Pull AddCommGrpCat.{u} c), globalContinuity P →
    let K := fun {X : Scheme.{u}} (b : X ⟶ T) => (inverseImage AddCommGrpCat.{u} b).obj F
    ∃ (φ : ∀ {i j} (r : j ⟶ i), K (a i) ⟶ (direct AddCommGrpCat.{u} c (D.map r)).obj (K (a j)))
      (ψ : ∀ i, K (a i) ⟶ (direct AddCommGrpCat.{u} c (d.π.app i)).obj (K m)),
      (∀ {i j} (r : j ⟶ i), (s.adj (a i)).unit.app F ≫
        (direct AddCommGrpCat.{u} c (a i)).map (φ r) ≫
        (directComp AddCommGrpCat.{u} c _ _ _ (tr r).symm).hom.app (K (a j)) =
        (s.adj (a j)).unit.app F) ∧
      (∀ i, (s.adj (a i)).unit.app F ≫ (direct AddCommGrpCat.{u} c (a i)).map (ψ i) ≫
        (directComp AddCommGrpCat.{u} c _ _ _ (leg i).symm).hom.app (K m) =
        (s.adj m).unit.app F) ∧
      ∀ (V : U.Etale) [CompactSpace V.left] [QuasiSeparatedSpace V.left],
        Universal (J := I)
          (L := ((relative AddCommGrpCat.{u} (m ≫ g) n).obj (K m)).obj (op V))
          (fun i => ((relative AddCommGrpCat.{u} (a i ≫ g) n).obj (K (a i))).obj (op V))
          (fun {i j} r => (classTransition P (a i ≫ g) (D.map r) (a j ≫ g)
            (by rw [← Category.assoc, tr]) (φ r) n).app (op V))
          (fun i => (classTransition P (a i ≫ g) (d.π.app i) (m ≫ g)
            (by rw [← Category.assoc, leg]) (ψ i) n).app (op V))
end Specs.GeoVolumeTwo.EtaRelativePointwise
