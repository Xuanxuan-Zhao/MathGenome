import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AmbientProjectiveTraceDuality
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteTwistPresentations
import Mathlib.RingTheory.RegularLocalRing.Defs

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.FiniteTwistPresentations (TwistSum)
open Specs.SchemeFoundations.CoherentModules (IsCoherent)
open Specs.DerivedFormalization.DerivedHomModels (Models rHomValue)
open Specs.DerivedFormalization.DerivedHomAdjunction (Cohomology)

universe u
namespace Specs.GeoVolumeTwo.TwistTrace
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

variable {A : CommRingCat.{u}} {n : ℕ} (M : ProjectiveComparison A n)

abbrev omega := (sheafStalk (CanonicalTwist M))⟦(n : ℤ)⟧

def Normalized (t : (RGamma M).obj (omega M) ⟶ scalarStalk A) : Prop :=
  (DerivedCategory.homologyFunctor _ 0).map t ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).hom.app
      (ModuleCat.of A A) =
    (DerivedCategory.homologyFunctor _ 0).map
      (((RGamma M).commShiftIso (n : ℤ)).hom.app (sheafStalk (CanonicalTwist M))) ≫
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).shiftIso (n : ℤ) 0 (n : ℤ)
      (add_zero _)).hom.app _ ≫
    (sectionCohomology M n (CanonicalTwist M)).hom ≫ coefficient M

def orderedTrace : Prop :=
  ∀ (A : CommRingCat.{u}) (n : ℕ), ∃ M : ProjectiveComparison A n,
    TracePairing M.T M.lower M.upper ∧
    ∃ t : (RGamma M).obj (omega M) ⟶ scalarStalk A, Normalized M t ∧ IsIso t

def resolution : Prop :=
  ∀ (A : CommRingCat.{u}) [IsRegularLocalRing A] (n : ℕ) (M : ProjectiveComparison A n)
    (F : (P M.p).Modules), IsCoherent F →
    ∃ (K : BoundedComplex (P M.p)) (q : K ⟶ (singleBounded (P M.p) 0).obj F),
      QuasiIso q.hom ∧
      ∀ i : ℤ, ∃ (m : ℕ) (a : Fin m → ℤ), Nonempty (K.obj.X i ≅ TwistSum M.p a)

variable (d : ℕ) {I : InternalMaps.{u}} {S : SignedModel I} (D : DerivedModel I S)

/-- The second shift adds the dimension of the local base to the relative dimension. -/
abbrev W := (omega M)⟦(d : ℤ)⟧

abbrev geometric :=
  CategoryTheory.Prod.sectL _ (W M d) ⋙ D.rHom (P M.p) ⋙ RGamma M

abbrev scalar (L : Models.{u,u} A) :=
  (boundedToPlus (P M.p) ⋙ RGamma M).op ⋙
    CategoryTheory.Prod.sectL _ ((scalarStalk A)⟦(d : ℤ)⟧) ⋙ rHomValue L

def shiftedTrace (t : (RGamma M).obj (omega M) ⟶ scalarStalk A) :
    (RGamma M).obj (W M d) ⟶ (scalarStalk A)⟦(d : ℤ)⟧ :=
  ((RGamma M).commShiftIso (d : ℤ)).hom.app _ ≫ (shiftFunctor _ (d : ℤ)).map t

/-- On all cohomology classes the comparison acts by derived sections and trace. -/
def Induced (C : SectionsComparison D) (L : Models.{u,u} A) (E : Cohomology L)
    (t : (RGamma M).obj (omega M) ⟶ scalarStalk A)
    (T : geometric M d D ⟶ scalar M d L) : Prop :=
  ∀ (G : DerivedCategory.Bounded (P M.p).Modules) (r : ℤ)
    (a : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) r).obj
      ((geometric M d D).obj (op G))),
    ∃ b : (boundedToPlus (P M.p)).obj G ⟶ (W M d)⟦r⟧,
      let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
      let J := onOpenDerived (⊤ : (P M.p).Opens)
      J.map (j.map b ≫ (j.commShiftIso r).hom.app _) ≫ (J.commShiftIso r).hom.app _ =
        baseComparison C (structuralMap M) ⊤ G (W M d) r a ∧
      E.equiv ((RGamma M).obj ((boundedToPlus (P M.p)).obj G))
        ((scalarStalk A)⟦(d : ℤ)⟧) r
          ((DerivedCategory.homologyFunctor _ r).map (T.app (op G)) a) =
        (RGamma M).map b ≫ ((RGamma M).commShiftIso r).hom.app _ ≫
          (shiftFunctor _ r).map (shiftedTrace M d t)

def duality : Prop :=
  ∀ (A : CommRingCat.{u}) [IsRegularLocalRing A] (d : ℕ)
    (_ : ringKrullDim A = (d : WithBot ℕ∞)) (n : ℕ),
    ∃ (M : ProjectiveComparison A n) (t : (RGamma M).obj (omega M) ⟶ scalarStalk A)
      (I : InternalMaps.{u}) (S : SignedModel I) (D : DerivedModel I S)
      (C : SectionsComparison D) (L : Models.{u,u} A) (E : Cohomology L)
      (T : geometric M d D ⟶ scalar M d L),
      TracePairing M.T M.lower M.upper ∧ Normalized M t ∧ Induced M d D C L E t T ∧
      ∀ F : (P M.p).Modules, IsCoherent F →
        IsIso (T.app (op ((singleBounded (P M.p) 0 ⋙ boundedQ (P M.p)).obj F)))

end Specs.GeoVolumeTwo.TwistTrace
