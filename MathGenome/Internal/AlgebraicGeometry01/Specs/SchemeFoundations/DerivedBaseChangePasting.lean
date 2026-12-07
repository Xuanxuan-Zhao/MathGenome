import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.HigherDirectImagesIndependentCoefficients
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.RightDerivedComposition

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)
open AdvancedHomologicalAlgebra.HigherDirectImagesIndependentCoefficients (relativeUnitIso)
open AdvancedHomologicalAlgebra.HigherDirectImagesOriginalTheory (RingedMap)
open AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonIsoIff)

universe u

namespace Specs.SchemeFoundations.DerivedBaseChangePasting

attribute [local instance] HasDerivedCategory.standard

section Schemes

variable {X Y Z : Scheme.{u}}

/-- The structure map on the actual underlying ringed spaces. -/
def ringedMap (f : X ⟶ Y) : RingedMap X.ringCatSheaf Y.ringCatSheaf :=
  ⟨f.base.hom, fun V => (f.app V.unop).hom, fun i =>
    congrArg RingCat.Hom.hom (f.toRingCatSheafHom.hom.naturality i).symm⟩

lemma compositionIsIso (a : X ⟶ Y) (b : Y ⟶ Z) (K : DerivedCategory.Plus X.Modules) :
    IsIso ((comparisonValue (Scheme.Modules.pushforward a) (Scheme.Modules.pushforward b)).app K) := by
  apply (comparisonIsoIff X.Modules Y.Modules Z.Modules
    (Scheme.Modules.pushforward a) (Scheme.Modules.pushforward b)).mpr _ K
  intro I hI
  exact relativeUnitIso.{u,u,u,u,u,u,u} (ringedMap a) (ringedMap b) I hI

/-- The normalized derived comparison for a composite of two direct-image functors. -/
def composePushforward (a : X ⟶ Y) (b : Y ⟶ Z) :
    (Scheme.Modules.pushforward a ⋙ Scheme.Modules.pushforward b).rightDerivedFunctorPlus ≅
      derivedPushforwardValue a ⋙ derivedPushforwardValue b := by
  let c := comparisonValue (Scheme.Modules.pushforward a) (Scheme.Modules.pushforward b)
  have hc : IsIso c := (NatTrans.isIso_iff_isIso_app c).mpr (compositionIsIso a b)
  exact @asIso _ _ _ _ c hc

/-- Apply the total right derived functor construction to a natural isomorphism. -/
def derivedIso {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [EnoughInjectives A] {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus where
  hom := e.hom.rightDerivedFunctorPlus
  inv := e.inv.rightDerivedFunctorPlus
  hom_inv_id := by rw [← NatTrans.rightDerivedFunctorPlus_comp, e.hom_inv_id]; simp
  inv_hom_id := by rw [← NatTrans.rightDerivedFunctorPlus_comp, e.inv_hom_id]; simp

/-- Identify successive derived pushforwards with the pushforward of the composite. -/
def mergePushforward (a : X ⟶ Y) (b : Y ⟶ Z) :
    derivedPushforwardValue a ⋙ derivedPushforwardValue b ≅ derivedPushforwardValue (a ≫ b) :=
  (composePushforward a b).symm ≪≫ derivedIso (Scheme.Modules.pushforwardComp a b)

variable {X' S T : Scheme.{u}}

/-- Direct image around a commutative square. -/
def pushforwardSquare {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    (h : a ≫ f = b ≫ g) :
    Scheme.Modules.pushforward a ⋙ Scheme.Modules.pushforward f ≅
      Scheme.Modules.pushforward b ⋙ Scheme.Modules.pushforward g :=
  Scheme.Modules.pushforwardComp a f ≪≫ Scheme.Modules.pushforwardCongr h ≪≫
    (Scheme.Modules.pushforwardComp b g).symm

/-- The unit of ordinary pullback followed by the comparison to derived direct image. -/
def pullbackUnit (a : X' ⟶ X) (M : X.Modules) :
    (DerivedCategory.Plus.singleFunctor X.Modules 0).obj M ⟶
      (derivedPushforwardValue a).obj
        ((DerivedCategory.Plus.singleFunctor X'.Modules 0).obj ((Scheme.Modules.pullback a).obj M)) :=
  (DerivedCategory.Plus.singleFunctor X.Modules 0).map
    ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M) ≫
    (unitOnStalk (Scheme.Modules.pushforward a)).app _

/-- The canonical comparison before taking cohomology and applying the ordinary adjunction. -/
def derivedComparison {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    (h : a ≫ f = b ≫ g) (M : X.Modules) :
    (derivedPushforwardValue f).obj ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M) ⟶
      (derivedPushforwardValue g).obj ((derivedPushforwardValue b).obj
        ((DerivedCategory.Plus.singleFunctor X'.Modules 0).obj ((Scheme.Modules.pullback a).obj M))) :=
  (derivedPushforwardValue f).map (pullbackUnit a M) ≫
    (composePushforward a f).inv.app _ ≫
    (pushforwardSquare h).hom.rightDerivedFunctorPlus.app _ ≫
    (composePushforward b g).hom.app _

end Schemes

/-- Two successive comparisons are the comparison for the pasted Cartesian square. -/
def pastingType : Prop :=
  ∀ {X X' S T X₂ T₂ : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    {a₂ : X₂ ⟶ X'} {b₂ : X₂ ⟶ T₂} {g₂ : T₂ ⟶ T}
    (h : IsPullback a b f g) (h₂ : IsPullback a₂ b₂ b g₂) (M : X.Modules),
    let N := (Scheme.Modules.pullback a).obj M
    let w : (a₂ ≫ a) ≫ f = b₂ ≫ (g₂ ≫ g) := (h₂.paste_horiz h).w
    derivedComparison h.w M ≫
      (derivedPushforwardValue g).map (derivedComparison h₂.w N) ≫
      (mergePushforward g₂ g).hom.app _ ≫
      (derivedPushforwardValue (g₂ ≫ g)).map
        ((derivedPushforwardValue b₂).map
          ((DerivedCategory.Plus.singleFunctor X₂.Modules 0).map
            ((Scheme.Modules.pullbackComp a₂ a).hom.app M))) =
    derivedComparison w M

end Specs.SchemeFoundations.DerivedBaseChangePasting
