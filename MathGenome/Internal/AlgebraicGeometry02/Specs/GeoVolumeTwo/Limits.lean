import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.CategoryTheory.PathCategory.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open GeoVolumeTwo
universe u w
noncomputable section

namespace GeoVolumeTwo.Approximation

def FP {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  QuasiCompact f ∧ QuasiSeparated f ∧ LocallyOfFinitePresentation f

/-- The finite flat finite presentation criterion for finite local freeness. -/
def FiniteLocallyFree {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f

end GeoVolumeTwo.Approximation

namespace Specs.GeoVolumeTwo.Limits
open _root_.GeoVolumeTwo.Approximation

def ringLimit : Prop :=
  ∀ {J : Type u} [Category.{u} J] [IsFiltered J] (R : J ⥤ CommRingCat.{u})
    (r : Cocone R), IsColimit r → Nonempty (IsLimit (Scheme.Spec.mapCone r.op))

def charts : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c →
    (∀ i, IsAffineHom (c.π.app i)) ∧
    Nonempty (IsColimit (Scheme.Γ.mapCocone c.op)) ∧
    ∀ (J : Type w) [Finite J] (U : J → c.pt.Opens), IsOpenCover U →
      (∀ j, IsAffineOpen (U j)) → ∃ (i : I) (V : J → (D.obj i).Opens),
        IsOpenCover V ∧ ∀ j, IsAffineOpen (V j) ∧ U j = c.π.app i ⁻¹ᵁ V j

def covers : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] (c : Cone D), IsLimit c →
    (∀ (J : Type w) [Finite J] (U : J → c.pt.Opens), IsOpenCover U →
      (∀ j, IsCompact (U j : Set c.pt)) → ∃ (i : I) (V : J → (D.obj i).Opens),
        IsOpenCover V ∧ ∀ j, IsCompact (V j : Set (D.obj i)) ∧ U j = c.π.app i ⁻¹ᵁ V j) ∧
    ∀ (i : I) (W : (D.obj i).Opens), c.π.app i ⁻¹ᵁ W = ⊤ →
      ∃ (j : I) (a : j ⟶ i), D.map a ⁻¹ᵁ W = ⊤

def maps : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c →
    ∀ {S X : Scheme.{u}} (t : D ⟶ (Functor.const I).obj S) (f : X ⟶ S)
      [LocallyOfFinitePresentation f] (a : c.pt ⟶ X),
      c.π ≫ t = (Functor.const _).map (a ≫ f) →
      ∃ (i : I) (g : D.obj i ⟶ X), c.π.app i ≫ g = a ∧ g ≫ f = t.app i

def equality : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] (c : Cone D), IsLimit c →
    ∀ {S X : Scheme.{u}} (t : D ⟶ (Functor.const I).obj S) (f : X ⟶ S)
      [LocallyOfFiniteType f] {i : I} (a b : D.obj i ⟶ X),
      t.app i = a ≫ f → t.app i = b ≫ f → c.π.app i ≫ a = c.π.app i ≫ b →
      ∃ (j : I) (p : j ⟶ i), D.map p ≫ a = D.map p ≫ b

def objects : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c → ∀ X : Over c.pt, FP X.hom →
    ∃ (i : I) (Y : Over (D.obj i)), FP Y.hom ∧ Nonempty ((baseChange (c.π.app i)).obj Y ≅ X)

/-- Finite generating graph and finitely many equations between parallel paths. -/
def diagrams : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c →
    ∀ (V : Type w) [Quiver.{w} V] [Finite V] [∀ x y : V, Finite (x ⟶ y)]
      (X : Paths V ⥤ Over c.pt), (∀ v, FP (X.obj v).hom) →
    ∀ (E : Type w) [Finite E] (s t : E → Paths V) (p q : ∀ e, s e ⟶ t e),
      (∀ e, X.map (p e) = X.map (q e)) →
      ∃ (i : I) (Y : Paths V ⥤ Over (D.obj i)), (∀ v, FP (Y.obj v).hom) ∧
        (∀ e, Y.map (p e) = Y.map (q e)) ∧ Nonempty (Y ⋙ baseChange (c.π.app i) ≅ X)

def properties : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c → ∀ (i : I) (X Y : Over (D.obj i)) (f : X ⟶ Y),
      FP X.hom → FP Y.hom → FP f.left →
      let g := ((baseChange (c.π.app i)).map f).left
      ∃ (j : I) (a : j ⟶ i), let h := ((baseChange (D.map a)).map f).left
        (Smooth g → Smooth h) ∧ (Etale g → Etale h) ∧
        (FiniteLocallyFree g → FiniteLocallyFree h) ∧ (IsClosedImmersion g → IsClosedImmersion h)

end Specs.GeoVolumeTwo.Limits
