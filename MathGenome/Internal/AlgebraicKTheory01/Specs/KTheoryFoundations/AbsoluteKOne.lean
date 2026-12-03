import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.GroupTheory.Abelianization.Defs
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.StableGeneralLinear

/-! Specifications for the abelianization model of absolute `K₁` (B03.Def). -/

noncomputable section

universe u v w

namespace KTheoryFoundations.Specs.AbsoluteKOne

open StableLinear (StableGL FiniteGL)

variable {R : Type u} {S : Type v} {T : Type w} [Ring R] [Ring S] [Ring T]

abbrev KOne (R : Type u) [Ring R] : Type u := Abelianization (StableGL R)

def of : StableGL R →* KOne R := Abelianization.of

def map (f : R →+* S) : KOne R →* KOne S := Abelianization.map (StableLinear.map f)

def addClass (x : StableGL R) : Additive (KOne R) := Additive.ofMul (of x)

def mapAdditive (f : R →+* S) : Additive (KOne R) →+ Additive (KOne S) :=
  (map f).toAdditive

section DefinitionTypes

-- A polymorphic type for a map between two rings involves both ring universes.
set_option linter.checkUnivs false

abbrev KOneType := ∀ (R : Type u) [Ring R], Type u
abbrev OfType := ∀ {R : Type u} [Ring R], StableGL R →* KOne R
abbrev MapType := ∀ {R : Type u} {S : Type v} [Ring R] [Ring S],
  (R →+* S) → KOne R →* KOne S
abbrev AddClassType := ∀ {R : Type u} [Ring R], StableGL R → Additive (KOne R)
abbrev MapAdditiveType := ∀ {R : Type u} {S : Type v} [Ring R] [Ring S],
  (R →+* S) → Additive (KOne R) →+ Additive (KOne S)

end DefinitionTypes

def MapOf : Prop := ∀ {R : Type u} {S : Type v} [Ring R] [Ring S]
    (f : R →+* S) (x : StableGL R), map f (of x) = of (StableLinear.map f x)

def MapOfFinite : Prop := ∀ {R : Type u} {S : Type v} [Ring R] [Ring S]
    (f : R →+* S) {n : ℕ} (A : FiniteGL R n),
  map f (of (StableLinear.ofFinite n A)) =
    of (StableLinear.ofFinite n (StableLinear.finiteMap f n A))

def MapId : Prop := ∀ (R : Type u) [Ring R],
  map (RingHom.id R) = MonoidHom.id (KOne R)

def MapComp : Prop := ∀ {R : Type u} {S : Type v} {T : Type w} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T), map (g.comp f) = (map g).comp (map f)

def AddClassMul : Prop := ∀ {R : Type u} [Ring R] (x y : StableGL R),
  addClass (x * y) = addClass x + addClass y

def MapAdditiveAddClass : Prop := ∀ {R : Type u} {S : Type v} [Ring R] [Ring S]
    (f : R →+* S) (x : StableGL R),
  mapAdditive f (addClass x) = addClass (StableLinear.map f x)

end KTheoryFoundations.Specs.AbsoluteKOne
