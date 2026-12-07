import Mathlib.AlgebraicGeometry.Morphisms.Proper
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteTypeMorphisms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u v

namespace Specs.SchemeFoundations.ProperMorphismCalculus

/-- A universally closed morphism induces a closed map on points after every scheme base change. -/
def universallyClosedIffIsClosedMapAfterBaseChange : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), UniversallyClosed f ↔
    ∀ {T P : Scheme.{u}} (g : T ⟶ S) (p : P ⟶ X) (q : P ⟶ T),
      IsPullback p q f g → IsClosedMap (q : P → T)

/-- Properness is separatedness, finite type, and universal closedness. -/
def isProperIffSeparatedFiniteTypeUniversallyClosed : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), IsProper f ↔
    IsSeparated f ∧ FiniteTypeMorphisms.isOfFiniteTypeValue f ∧ UniversallyClosed f

def universallyClosedLocalOnTarget : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) {I : Type v}
    (U : I → S.Opens), iSup U = ⊤ →
      (UniversallyClosed f ↔ ∀ i, UniversallyClosed (f ∣_ U i))

def isProperLocalOnTarget : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) {I : Type v}
    (U : I → S.Opens), iSup U = ⊤ →
      (IsProper f ↔ ∀ i, IsProper (f ∣_ U i))

def universallyClosedStableUnderBaseChange : Prop :=
  ∀ {X S T P : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S}
    {p : P ⟶ X} {q : P ⟶ T},
      IsPullback p q f g → UniversallyClosed f → UniversallyClosed q

def isProperStableUnderBaseChange : Prop :=
  ∀ {X S T P : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S}
    {p : P ⟶ X} {q : P ⟶ T},
      IsPullback p q f g → IsProper f → IsProper q

def universallyClosedStableUnderComposition : Prop :=
  ∀ {X S Z : Scheme.{u}} (f : X ⟶ S) (g : S ⟶ Z),
    UniversallyClosed f → UniversallyClosed g → UniversallyClosed (f ≫ g)

def isProperStableUnderComposition : Prop :=
  ∀ {X S Z : Scheme.{u}} (f : X ⟶ S) (g : S ⟶ Z),
    IsProper f → IsProper g → IsProper (f ≫ g)

end Specs.SchemeFoundations.ProperMorphismCalculus
