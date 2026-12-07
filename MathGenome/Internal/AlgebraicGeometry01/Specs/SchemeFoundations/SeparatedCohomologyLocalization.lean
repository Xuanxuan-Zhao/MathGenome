import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import Mathlib.AlgebraicGeometry.Modules.Tilde
import MathGenome.Internal.LinearAlgebraicGroups.Specs.LinearAlgebraicGroups.Cohomology.ArithmeticCohomologyBaseChange

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
open _root_.SchemeFoundations.DerivedSchemeSections

universe u
noncomputable section

namespace Specs.SchemeFoundations.SeparatedCohomologyLocalization

/-- The cohomology presheaf with its action by the structure sheaf of the base. -/
abbrev localCohomology {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) (F : X.Modules) (q : ℕ) : (Spec A).PresheafOfModules :=
  (Specs.SchemeFoundations.DerivedSchemeSections.localCohomologyValue p q).obj F

/-- The same presheaf with its action restricted to the original base ring. -/
def basePresheaf {A : CommRingCat.{u}} (P : (Spec A).PresheafOfModules) :
    (Spec A).Opensᵒᵖ ⥤ ModuleCat.{u} A :=
  ((PresheafOfModules.forgetToPresheafModuleCat (op ⊤)
      (initialOpOfTerminal isTerminalTop)).obj P) ⋙
    ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom

/-- The global section of the cohomology presheaf has the original
base-ring action on the cohomology of the source. -/
def globalEvaluationType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) (F : X.Modules) (q : ℕ),
    Nonempty ((basePresheaf (localCohomology p F q)).obj (op ⊤) ≅
      (Specs.SchemeFoundations.DerivedSchemeSections.baseCohomologyValue p ⊤ q).obj F)

/-- The actual restriction maps on principal opens are localization maps.
Their compatibility under further restriction uses the presheaf's maps. -/
def principalLocalizationType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    [CompactSpace X] [IsSeparated p] (F : X.Modules), F.IsQuasicoherent →
    ∀ (q : ℕ) (a : A),
      let P := basePresheaf (localCohomology p F q)
      IsLocalizedModule.Away a (P.map (PrimeSpectrum.basicOpen a).leTop.op).hom

/-- The associated sheaf of the global cohomology module is the higher
direct image on the affine base. -/
def associatedHigherDirectImageType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    [CompactSpace X] [IsSeparated p] (F : X.Modules), F.IsQuasicoherent →
    ∀ q : ℕ, Nonempty
      (AlgebraicGeometry.tilde
        ((Specs.SchemeFoundations.DerivedSchemeSections.baseCohomologyValue p ⊤ q).obj F) ≅
          (Specs.SchemeFoundations.DerivedSchemeSections.higherDirectImageValue p q).obj F)

/-- The adjoint of the base-change isomorphism is the cohomology map
induced by the unit of pullback and pushforward. -/
def flatBaseChangeType : Prop :=
  ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B), φ.Flat →
    ∀ (X : SchemeOverRing A) [CompactSpace X.left] [IsSeparated X.hom] (F : X.left.Modules),
      F.IsQuasicoherent → CohomologyBaseChange φ X F

end Specs.SchemeFoundations.SeparatedCohomologyLocalization
