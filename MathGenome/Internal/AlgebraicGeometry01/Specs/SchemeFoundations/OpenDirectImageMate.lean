import Mathlib.AlgebraicGeometry.Modules.Sheaf

open AlgebraicGeometry CategoryTheory Functor
open CategoryTheory.Limits (PreservesFiniteLimits PreservesFiniteColimits)
open Scheme.Modules

universe u

namespace Specs.SchemeFoundations.OpenDirectImageMate

noncomputable section

variable {X X' S T : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}

/-- The two iterated direct images of a commutative square. -/
def pushforwardSquare (w : a ≫ f = b ≫ g) :
    pushforward a ⋙ pushforward f ≅ pushforward b ⋙ pushforward g :=
  pushforwardComp a f ≪≫ pushforwardCongr w ≪≫ (pushforwardComp b g).symm

def unadjointedType := ∀ {X X' S T : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S},
    a ≫ f = b ≫ g → (pushforward f ⟶ (pullback a ⋙ pushforward b) ⋙ pushforward g)

/-- Apply direct image to the coefficient unit and identify the iterated direct images. -/
def unadjointedValue : unadjointedType.{u} := fun {_ _ _ _ a f b g} w =>
  (pushforward f).leftUnitor.inv ≫
    whiskerRight (pullbackPushforwardAdjunction a).unit (pushforward f) ≫
    (Functor.associator _ _ _).hom ≫ whiskerLeft (pullback a) (pushforwardSquare w).hom ≫
    (Functor.associator (pullback a) (pushforward b) (pushforward g)).inv

def comparisonType := ∀ {X X' S T : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S},
    a ≫ f = b ≫ g → (pushforward f ⋙ pullback g ⟶ pullback a ⋙ pushforward b)

/-- The mate along the ordinary pullback–pushforward adjunction of the base map. -/
def comparisonValue : comparisonType.{u} := fun {_ _ _ _ _ _ _ g} w =>
  whiskerRight (unadjointedValue w) (pullback g) ≫
    (Functor.associator _ _ _).hom ≫
    whiskerLeft _ (pullbackPushforwardAdjunction g).counit ≫
    (Functor.rightUnitor _).hom

def comparisonAdjunctionType : Prop :=
  ∀ {X X' S T : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    (w : a ≫ f = b ≫ g) (M : X.Modules),
    ((pullbackPushforwardAdjunction g).homEquiv _ _) ((comparisonValue w).app M) =
      (unadjointedValue w).app M

def leftOpenImmersionType : Prop :=
  ∀ {X X' S T : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S},
    IsPullback a b f g → [IsOpenImmersion g] → IsOpenImmersion a

def openPullbackExactType : Prop :=
  ∀ {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j],
    PreservesFiniteLimits (pullback j) ∧ PreservesFiniteColimits (pullback j)

def openPullbackInjectiveType : Prop :=
  ∀ {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (M : Y.Modules),
    Injective M → Injective ((pullback j).obj M)

def openPullbackCounitType : Prop :=
  ∀ {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j],
    IsIso (pullbackPushforwardAdjunction j).counit

def comparisonIsIsoType : Prop :=
  ∀ {X X' S T : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    (h : IsPullback a b f g) [IsOpenImmersion g], IsIso (comparisonValue h.w)

/-- The same mate expressed using open restriction for its two inverse images. -/
def restrictionComparison (w : a ≫ f = b ≫ g) [IsOpenImmersion a] [IsOpenImmersion g] :
    pushforward f ⋙ restrictFunctor g ⟶ restrictFunctor a ⋙ pushforward b :=
  whiskerLeft _ (restrictFunctorIsoPullback g).hom ≫ comparisonValue w ≫
    whiskerRight (restrictFunctorIsoPullback a).inv _

/-- On each open, both sides are sections on the same inverse-image open in X.
The section comparison is the restriction along this equality, with the scalar
action given by the same two maps from the section ring of T. -/
def comparisonSectionsType : Prop :=
  ∀ {X X' S T : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    (h : IsPullback a b f g) [IsOpenImmersion a] [IsOpenImmersion g]
    (V : T.Opens),
    ∃ e : a ''ᵁ (b ⁻¹ᵁ V) = f ⁻¹ᵁ (g ''ᵁ V),
      (∀ M : X.Modules, ((restrictionComparison h.w).app M).app V =
        M.presheaf.map (eqToHom e).op) ∧
      (g.appIso V).inv ≫ f.app (g ''ᵁ V) ≫ X.presheaf.map (eqToHom e).op =
        b.app V ≫ (a.appIso (b ⁻¹ᵁ V)).inv

end

end Specs.SchemeFoundations.OpenDirectImageMate
