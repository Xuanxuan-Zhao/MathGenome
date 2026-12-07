import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.GrothendieckEdges
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.CechToCohomology

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open AdvancedHomologicalAlgebra.GrothendieckSpectralSequence
open AdvancedHomologicalAlgebra.GrothendieckEdges
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)
open Specs.AdvancedHomologicalAlgebra.ClassicalDerivedValues
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition
open SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.DerivedSchemeSections

universe u

namespace Specs.SchemeFoundations.AcyclicPushforwardCohomology

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)

local notation "P" => Scheme.Modules.pushforward f
local notation "G" => sections U
local notation "T" => inverseImageScalars f U

/-- Sections of the pushforward are sections on the inverse image, with
the module action pulled back along the actual map of structure sheaves. -/
def sectionsPushforwardIso : P ⋙ G ≅ sections (f ⁻¹ᵁ U) ⋙ T :=
  Iso.refl _

/-- The abutment comparison, from the derived composite and exact restriction
of scalars to the ordinary cohomology of the inverse image. -/
def targetCohomologyIso (n : ℕ) :
    rightValue (P ⋙ G) n ≅ cohomologyValue (f ⁻¹ᵁ U) n ⋙ T :=
  natRightDerivedIso (P ⋙ G) n ≪≫ rightDerivedIso (sectionsPushforwardIso f U) n ≪≫
    rightDerivedPostcompose (sections (f ⁻¹ᵁ U)) T n

/-- The row edge, induced by the unit from the stalk of the ordinary
pushforward into the derived pushforward of a stalk. -/
def rowEdgeValue (L : Package P G) (n : ℕ) :
    P ⋙ cohomologyValue U n ⟶ cohomologyValue (f ⁻¹ᵁ U) n ⋙ T :=
  (isoWhiskerLeft P (natRightDerivedIso G n)).inv ≫
    derivedFirstEdge P G L n ≫ (targetCohomologyIso f U n).hom

/-- The column edge, induced by the normalized truncation at degree n
of the derived pushforward. -/
def columnEdgeValue (L : Package P G) (E : ObjectEdges P G L) (n : ℕ) :
    cohomologyValue (f ⁻¹ᵁ U) n ⋙ T ⟶ higherDirectImageValue f n ⋙ G :=
  (targetCohomologyIso f U n).inv ≫
    classicalColumn P G (E.truncation n) E.degreeZero ≫
    (isoWhiskerRight (natRightDerivedIso P n) G).hom

/-- The normalized derived composition on bounded-below inputs, globally
and on every target open. -/
def derivedCompositionType : Prop :=
  compositionType.{u} ∧ compositionOnOpenType.{u}

/-- Leray on an arbitrary target open, and its two degeneration comparisons
for sheaves. The package includes the derived second page and convergence.
The edges are natural transformations in the original sheaf, with the
section-ring actions on both sides and with no conditions on the morphism. -/
def lerayType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens),
    ∃ (L : Package (Scheme.Modules.pushforward f) (sections U))
      (E : ObjectEdges (Scheme.Modules.pushforward f) (sections U) L),
      (∀ (M : X.Modules),
        (∀ q : ℕ, 0 < q → IsZero ((higherDirectImageValue f q).obj M)) →
        ∀ n : ℕ, IsIso ((rowEdgeValue f U L n).app M)) ∧
      (∀ (M : X.Modules),
        (∀ p q : ℕ, 0 < p →
          IsZero ((cohomologyValue U p).obj ((higherDirectImageValue f q).obj M))) →
        ∀ n : ℕ, IsIso ((columnEdgeValue f U L E n).app M))

section Restriction

/-- Hypercohomology on an open, before specializing a derived input to a sheaf. -/
def hyperValue {X : Scheme.{u}} (U : X.Opens) (n : ℤ) :
    DerivedCategory.Plus X.Modules ⥤ ModuleCat.{u} Γ(X, U) :=
  (sections U).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor _ n

/-- The comparison with exact postcomposition, using the canonical
identification of cohomology after an exact functor. -/
def hyperPostcomposeValue {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    [EnoughInjectives A] [EnoughInjectives B]
    (F : A ⥤ B) (J : B ⥤ C) [F.Additive] [J.Additive]
    [PreservesFiniteLimits J] [PreservesFiniteColimits J] (n : ℤ) :
    (F ⋙ J).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor C n ⟶
      (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B n) ⋙ J :=
  whiskerRight (comparisonValue F J) (DerivedCategory.Plus.homologyFunctor C n) ≫
    whiskerLeft F.rightDerivedFunctorPlus (derivedTruncationEdge J n) ≫
    (Functor.associator _ _ _).inv

/-- The coefficient functor for an inclusion of target opens. -/
abbrev openScalars {Y : Scheme.{u}} {U V : Y.Opens} (h : V ≤ U) :
    ModuleCat.{u} Γ(Y, V) ⥤ ModuleCat.{u} Γ(Y, U) :=
  ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom

/-- The restriction of hypercohomology induced by the actual restriction of sections. -/
def hyperRestrictionValue {Y : Scheme.{u}} {U V : Y.Opens}
    (h : V ≤ U) (n : ℤ) : hyperValue U n ⟶ hyperValue V n ⋙ openScalars h :=
  whiskerRight (sectionsRestriction h).rightDerivedFunctorPlus
    (DerivedCategory.Plus.homologyFunctor _ n) ≫
    hyperPostcomposeValue (sections V) (openScalars h) n

/-- The same restriction on degree-zero inputs in the classical section
cohomology coordinates. -/
def stalkRestrictionValue {Y : Scheme.{u}} {U V : Y.Opens}
    (h : V ≤ U) (n : ℕ) : cohomologyValue U n ⟶ cohomologyValue V n ⋙ openScalars h :=
  (natRightDerivedIso (sections U) n).inv ≫
    whiskerLeft (DerivedCategory.Plus.singleFunctor Y.Modules 0) (hyperRestrictionValue h n) ≫
    (isoWhiskerRight (natRightDerivedIso (sections V) n) (openScalars h)).hom

/-- Identify the iterated derived abutment with the cohomology on the inverse image. -/
def iteratedAbutmentIso (L : Package P G) (n : ℕ) :
    (DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙ (Functor.rightDerivedFunctorPlus P)) ⋙
      hyperValue U n ≅ cohomologyValue (f ⁻¹ᵁ U) n ⋙ T := by
  letI := L.comparison_isIso
  letI : IsIso (comparisonValue P G) := NatIso.isIso_of_isIso_app _
  exact isoWhiskerLeft (DerivedCategory.Plus.singleFunctor X.Modules 0)
    (isoWhiskerRight (asIso (comparisonValue P G)).symm
      (DerivedCategory.Plus.homologyFunctor _ (n : ℤ))) ≪≫ targetCohomologyIso f U n

/-- Restriction on the abutment, expressed via the canonical derived
composition and the two scalar restrictions. -/
def abutmentRestrictionValue {V : Y.Opens} (h : V ≤ U) (L : Package P G)
    (L' : Package P (sections V)) (n : ℕ) :
    cohomologyValue (f ⁻¹ᵁ U) n ⋙ T ⟶
      (cohomologyValue (f ⁻¹ᵁ V) n ⋙ inverseImageScalars f V) ⋙ openScalars h :=
  (iteratedAbutmentIso f U L n).inv ≫
    whiskerLeft (DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙ (Functor.rightDerivedFunctorPlus P))
      (hyperRestrictionValue h n) ≫
    (isoWhiskerRight (iteratedAbutmentIso f V L' n) (openScalars h)).hom

/-- Both canonical edges commute with restriction to a smaller target open.
The commuting diagrams also apply to their inverse isomorphisms wherever
the corresponding vanishing condition holds. -/
def edgeRestrictionType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U)
    (L : Package (Scheme.Modules.pushforward f) (sections U))
    (L' : Package (Scheme.Modules.pushforward f) (sections V))
    (E : ObjectEdges (Scheme.Modules.pushforward f) (sections U) L)
    (E' : ObjectEdges (Scheme.Modules.pushforward f) (sections V) L')
    (M : X.Modules) (n : ℕ),
      (rowEdgeValue f U L n).app M ≫ (abutmentRestrictionValue f U h L L' n).app M =
        (stalkRestrictionValue h n).app ((Scheme.Modules.pushforward f).obj M) ≫
          (openScalars h).map ((rowEdgeValue f V L' n).app M) ∧
      (abutmentRestrictionValue f U h L L' n).app M ≫
          (openScalars h).map ((columnEdgeValue f V L' E' n).app M) =
        (columnEdgeValue f U L E n).app M ≫
          (sectionsRestriction h).app ((higherDirectImageValue f n).obj M)

end Restriction

end Specs.SchemeFoundations.AcyclicPushforwardCohomology
