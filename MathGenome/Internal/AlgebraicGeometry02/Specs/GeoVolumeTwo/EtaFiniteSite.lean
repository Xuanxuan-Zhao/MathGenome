import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaBasis
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaImages
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Limits

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite GeoVolumeTwo
open GeoVolumeTwo.Approximation
universe u w
noncomputable section
namespace GeoVolumeTwo.FiniteSite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def Good {S : Scheme.{u}} (U : Over S) := FP U.hom ∧ Etale U.hom

open GeoVolumeTwo.Etale
variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}}
variable {A : Type (u+1)} [Category.{u} A] {d : continuousChange.{u}}

def idProjection {S : Scheme.{u}} (p : S ⟶ S) (h : p = 𝟙 S) (U : S.Etale) :
    (change p).obj U ⟶ U :=
  MorphismProperty.Over.homMk (pullback.fst U.hom p)
    (by rw [pullback.condition, h, Category.comp_id]; rfl) trivial

structure System (D : I ⥤ Scheme.{u}) (A : Type (u+1)) [Category.{u} A]
    (d : continuousChange.{u}) where
  F (i : I) : Sh (D.obj i) A
  tr {i j : I} (a : j ⟶ i) : F i ⟶ (direct A d (D.map a)).obj (F j)
  unit (i : I) (U : (D.obj i).Etale) :
    (tr (𝟙 i)).hom.app (op U) =
      (F i).obj.map (idProjection _ (D.map_id i) U).op
  comp {i j k : I} (a : j ⟶ i) (b : k ⟶ j) :
    tr (b ≫ a) = tr a ≫ (direct A d (D.map a)).map (tr b) ≫
      (directComp A d _ _ _ (D.map_comp b a)).hom.app (F k)

variable (S : System D A d) (c : Cone D)
abbrev Legs (G : Sh c.pt A) :=
  ∀ i, S.F i ⟶ (direct A d (c.π.app i)).obj G

def Compatible {G : Sh c.pt A} (l : Legs S c G) : Prop :=
  ∀ {i j : I} (a : j ⟶ i), l i = S.tr a ≫ (direct A d (D.map a)).map (l j) ≫
    (directComp A d _ _ _ (c.w a).symm).hom.app G

/-- Colimit of the inverse images, with all legs transposed by adjunction. -/
def ColimitSheaf {G : Sh c.pt A} (l : Legs S c G) : Prop :=
  Compatible S c l ∧ ∀ (H : Sh c.pt A) (m : Legs S c H), Compatible S c m →
    ∃! f : G ⟶ H, ∀ i, l i ≫ (direct A d (c.π.app i)).map f = m i

variable {i : I} (U : (D.obj i).Etale)
abbrev value (j : Over i) :=
  (S.F j.left).obj.obj (op ((change (D.map j.hom)).obj U))

def step {j k : Over i} (a : k ⟶ j) : value S U j ⟶ value S U k :=
  (S.tr a.left).hom.app (op ((change (D.map j.hom)).obj U)) ≫
    (S.F k.left).obj.map (((MorphismProperty.Over.pullbackComp
      (P := @AlgebraicGeometry.Etale) (Q := ⊤) (D.map a.left) (D.map j.hom)
      (D.map k.hom) (by rw [← D.map_comp, Over.w])).hom.app U).op)

def leg {G : Sh c.pt A} (l : Legs S c G) (j : Over i) :
    value S U j ⟶ G.obj.obj (op ((change (c.π.app i)).obj U)) :=
  (l j.left).hom.app (op ((change (D.map j.hom)).obj U)) ≫
    G.obj.map (((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale)
      (Q := ⊤) _ _ _ (c.w j.hom).symm).hom.app U).op)

def Formula (D : I ⥤ Scheme.{u}) (c : Cone D) (A : Type (u+1)) [Category.{u} A] : Prop :=
  ∀ (d : continuousChange.{u}) (S : System D A d),
    (∃ (G : Sh c.pt A) (l : Legs S c G), ColimitSheaf S c l) ∧
    ∀ (G : Sh c.pt A) (l : Legs S c G), ColimitSheaf S c l →
    ∀ (i : I) (U : (D.obj i).Etale), qcqs _ U →
      (∀ j : Over i, step S U (𝟙 j) = 𝟙 _) ∧
      (∀ {j k r : Over i} (a : k ⟶ j) (b : r ⟶ k),
        step S U (b ≫ a) = step S U a ≫ step S U b) ∧
      (∀ {j k : Over i} (a : k ⟶ j), step S U a ≫ leg S c U l k = leg S c U l j) ∧
      ∀ (B : A) (m : ∀ j : Over i, value S U j ⟶ B),
        (∀ {j k : Over i} (a : k ⟶ j), step S U a ≫ m k = m j) →
        ∃! f : G.obj.obj (op ((change (c.π.app i)).obj U)) ⟶ B,
          ∀ j, leg S c U l j ≫ f = m j
end GeoVolumeTwo.FiniteSite

namespace Specs.GeoVolumeTwo.EtaFiniteSite
open _root_.GeoVolumeTwo.FiniteSite

def objects : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c →
    ∀ X : Over c.pt, Good X →
      ∃ (i : I) (Y : Over (D.obj i)), Good Y ∧ Nonempty ((baseChange (c.π.app i)).obj Y ≅ X)

def diagrams : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c →
    ∀ (V : Type w) [Quiver.{w} V] [Finite V] [∀ x y : V, Finite (x ⟶ y)]
      (X : Paths V ⥤ Over c.pt), (∀ v, Good (X.obj v)) →
    ∀ (E : Type w) [Finite E] (s t : E → Paths V) (p q : ∀ e, s e ⟶ t e),
      (∀ e, X.map (p e) = X.map (q e)) →
      ∃ (i : I) (Y : Paths V ⥤ Over (D.obj i)), (∀ v, Good (Y.obj v)) ∧
        (∀ e, Y.map (p e) = Y.map (q e)) ∧ Nonempty (Y ⋙ baseChange (c.π.app i) ≅ X)


def equalities : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c →
    ∀ (i : I) (X Y : Over (D.obj i)), Good X → Good Y → ∀ (a b : X ⟶ Y),
      (baseChange (c.π.app i)).map a = (baseChange (c.π.app i)).map b →
      ∃ (j : I) (p : j ⟶ i), (baseChange (D.map p)).map a = (baseChange (D.map p)).map b

def covers : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c →
    ∀ (i : I) (J : Type w) [Finite J] (X : J → Over (D.obj i)) (Y : Over (D.obj i)),
      (∀ t, Good (X t)) → Good Y → ∀ a : ∀ t, X t ⟶ Y,
      (⋃ t, Set.range ((baseChange (c.π.app i)).map (a t)).left) = Set.univ →
      ∃ (j : I) (p : j ⟶ i),
        (⋃ t, Set.range ((baseChange (D.map p)).map (a t)).left) = Set.univ

def sections : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c →
    Formula D c AddCommGrpCat.{u} ∧
      ∀ (R : Type u) [CommRing R], Formula D c (ModuleCat.{u} R)

end Specs.GeoVolumeTwo.EtaFiniteSite
