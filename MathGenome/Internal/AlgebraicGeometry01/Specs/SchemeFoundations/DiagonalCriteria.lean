import Mathlib.AlgebraicGeometry.Morphisms.Immersion

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u v

namespace Specs.SchemeFoundations.DiagonalCriteria

/-- The canonical diagonal is an immersion. -/
def diagonalIsImmersion : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), IsImmersion (pullback.diagonal f)

/-- The diagonal factors as a closed immersion into an open subscheme of the fiber product. -/
def diagonalFactorsThroughOpen : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S),
    ∃ (U : (pullback f f).Opens) (i : X ⟶ U),
      IsClosedImmersion i ∧ i ≫ U.ι = pullback.diagonal f

def separatedIffClosedImmersion : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S),
    IsSeparated f ↔ IsClosedImmersion (pullback.diagonal f)

def separatedIffClosedImage : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S),
    IsSeparated f ↔ IsClosed (Set.range (pullback.diagonal f))

def quasiSeparatedIffQuasiCompactDiagonal : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S),
    QuasiSeparated f ↔ QuasiCompact (pullback.diagonal f)

def separatedLocalOnTarget : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) {I : Type v}
    (U : I → S.Opens), iSup U = ⊤ →
      (IsSeparated f ↔ ∀ i, IsSeparated (f ∣_ U i))

def quasiSeparatedLocalOnTarget : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) {I : Type v}
    (U : I → S.Opens), iSup U = ⊤ →
      (QuasiSeparated f ↔ ∀ i, QuasiSeparated (f ∣_ U i))

def separatedStableUnderComposition : Prop :=
  ∀ {X S Z : Scheme.{u}} (f : X ⟶ S) (g : S ⟶ Z),
    IsSeparated f → IsSeparated g → IsSeparated (f ≫ g)

def quasiSeparatedStableUnderComposition : Prop :=
  ∀ {X S Z : Scheme.{u}} (f : X ⟶ S) (g : S ⟶ Z),
    QuasiSeparated f → QuasiSeparated g → QuasiSeparated (f ≫ g)

def separatedStableUnderBaseChange : Prop :=
  ∀ {X S X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {p : X' ⟶ X} {f' : X' ⟶ S'},
      IsPullback p f' f g → IsSeparated f → IsSeparated f'

def quasiSeparatedStableUnderBaseChange : Prop :=
  ∀ {X S X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {p : X' ⟶ X} {f' : X' ⟶ S'},
      IsPullback p f' f g → QuasiSeparated f → QuasiSeparated f'

def affineIsSeparated : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), IsAffineHom f → IsSeparated f

/-- The graph has projections the identity of `T` and the given map from `T` to `X`. -/
def graphIsClosedImmersion : Prop :=
  ∀ {T X S : Scheme.{u}} (f : X ⟶ S) (t : T ⟶ S) (h : T ⟶ X)
    (comm : t = h ≫ f), IsSeparated f →
      IsClosedImmersion (pullback.lift (𝟙 T) h ((Category.id_comp t).trans comm))

end Specs.SchemeFoundations.DiagonalCriteria
