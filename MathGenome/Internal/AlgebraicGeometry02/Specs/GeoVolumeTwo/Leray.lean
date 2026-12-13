import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatHigherImageBaseChange
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.AcyclicPushforwardCohomology
open AdvancedHomologicalAlgebra.GrothendieckSpectralSequence
open AdvancedHomologicalAlgebra.GrothendieckEdges
open GeoVolumeTwo

universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.Leray
variable {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.Opens)

abbrev Boundary :=
  (higherDirectImage g 1 ⋙ sections U) ⟶
    (Scheme.Modules.pushforward g ⋙ cohomology U 2)

def ExactAtOpen (L : Package (Scheme.Modules.pushforward g) (sections U))
    (E : ObjectEdges _ _ L) (d : Boundary g U) : Prop :=
  ∀ F : X.Modules, ClassicalFiveTerms
    ((rowEdgeValue g U L 1).app F)
    ((columnEdgeValue g U L E 1).app F)
    (d.app F)
    ((rowEdgeValue g U L 2).app F)

open SchemeFoundations.LineBundles in
def structureMap : unit Y ⟶ (Scheme.Modules.pushforward g).obj (unit X) :=
  (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (unit Y) ≫
    (Scheme.Modules.pushforward g).map (pullbackUnitIso g).hom

end GeoVolumeTwo.Leray

namespace Specs.GeoVolumeTwo.Leray
open _root_.GeoVolumeTwo.Leray

def fiveTerms : Prop :=
  ∀ {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.Opens)
    (L : Package (Scheme.Modules.pushforward g) (sections U))
    (E : ObjectEdges _ _ L), ∃ d : Boundary g U, ExactAtOpen g U L E d

def pullback : Prop :=
  ∀ {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIso (_root_.GeoVolumeTwo.Leray.structureMap g)]
    (U : Y.Opens) (L : Package (Scheme.Modules.pushforward g) (sections U))
    (E : ObjectEdges _ _ L), ∃ d : Boundary g U,
      let pb := fun n => (cohomology U n).map (_root_.GeoVolumeTwo.Leray.structureMap g) ≫
        (rowEdgeValue g U L n).app (_root_.SchemeFoundations.LineBundles.unit X)
      ClassicalFiveTerms (pb 1)
        ((columnEdgeValue g U L E 1).app (_root_.SchemeFoundations.LineBundles.unit X))
        (d.app (_root_.SchemeFoundations.LineBundles.unit X) ≫
          inv ((cohomology U 2).map (_root_.GeoVolumeTwo.Leray.structureMap g))) (pb 2)

def restriction : Prop :=
  edgeRestrictionType.{u} ∧
  ∀ {X Y : Scheme.{u}} (g : X ⟶ Y),
    ∃ (L : ∀ U : Y.Opens, Package (Scheme.Modules.pushforward g) (sections U))
      (E : ∀ U, ObjectEdges _ _ (L U)) (d : ∀ U, Boundary g U),
      (∀ U, ExactAtOpen g U (L U) (E U) (d U)) ∧
      ∀ {U V : Y.Opens} (h : V ≤ U) (F : X.Modules),
        (d U).app F ≫ (stalkRestrictionValue h 2).app ((Scheme.Modules.pushforward g).obj F) =
          (sectionsRestriction h).app ((higherDirectImage g 1).obj F) ≫
            (openScalars h).map ((d V).app F)

/- On affine targets the only surviving arrow is the column isomorphism.
Use it to identify the middle terms for both the original and localized
morphisms with source cohomology, with base change induced by the unit. -/
open Specs.SchemeFoundations.SeparatedCohomologyLocalization in
def localization : Prop :=
  flatBaseChangeType.{u} ∧ associatedHigherDirectImageType.{u} ∧
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (g : X ⟶ Spec A)
    [CompactSpace X] [IsSeparated g] (F : X.Modules), F.IsQuasicoherent →
    ∃ (L : Package (Scheme.Modules.pushforward g) (sections ⊤))
      (E : ObjectEdges _ _ L),
      IsIso ((columnEdgeValue g ⊤ L E 1).app F) ∧
      ∀ n : ℕ, 0 < n →
        IsZero ((cohomology (⊤ : (Spec A).Opens) n).obj ((Scheme.Modules.pushforward g).obj F))

/-- In particular the actual derived image comparison is invertible on localization squares. -/
def flatImages : Prop := Specs.SchemeFoundations.FlatHigherImageBaseChange.flatBaseChangeType.{u}

open LinearAlgebraicGroups.Specs
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
open Specs.SchemeFoundations.AffineCoverCohomology (sectionCohomologyIso)
open Specs.SchemeFoundations.HigherImageBaseChangeMap (unadjointed)

/-- For every localization, including at a prime, compare the two routes
on each class in H¹. The left side takes sections of the adjoint of the
higher direct image comparison. The right side uses the pullback unit
on cohomology. Restriction of scalars leaves the elements unchanged. -/
def localizationSquare : Prop :=
  ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (S : Submonoid A) [IsLocalization S B]
    (X : OrderedCechComparison.SchemeOverRing A) [CompactSpace X.left] [IsSeparated X.hom]
    (F : X.left.Modules), F.IsQuasicoherent →
    let φ := algebraMap A B
    let Y := (changeBase φ).obj X
    let G := fibreSheaf φ X F
    let w := fibreProjection_over φ X
    ∃ e : (ModuleCat.extendScalars.{u,u,u} φ).obj ((OrderedCechComparison.cohomology X 1).obj F) ≅
        (OrderedCechComparison.cohomology Y 1).obj G,
      let m := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _ e.hom
      OrderedCechComparison.IsCohomologyMap φ (fibreProjection φ X) w
        (fibreCoefficientMap φ X F) 1 m ∧
      ∀ (L : Package (Scheme.Modules.pushforward X.hom) (sections ⊤))
        (E : ObjectEdges _ _ L)
        (L' : Package (Scheme.Modules.pushforward Y.hom) (sections ⊤))
        (E' : ObjectEdges _ _ L') (x : (OrderedCechComparison.cohomology X 1).obj F),
        (unadjointed w 1 F).app ⊤
            ((columnEdgeValue X.hom ⊤ L E 1).app F ((sectionCohomologyIso X.hom 1).hom.app F x)) =
          (columnEdgeValue Y.hom ⊤ L' E' 1).app G ((sectionCohomologyIso Y.hom 1).hom.app G (m x))

end Specs.GeoVolumeTwo.Leray
