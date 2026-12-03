import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

namespace Specs.KTheoryFoundations

universe u v

/-- The group completion is additive localization at the whole monoid. -/
abbrev MonoidCompletion (M : Type u) [AddCommMonoid M] : Type u :=
  Algebra.GrothendieckAddGroup M

def completionType.{w} := (M : Type w) → [AddCommMonoid M] → Type w

namespace MonoidCompletion

variable {M : Type u} [AddCommMonoid M]
variable {A : Type v} [AddCommGroup A]

/-- The class of a pair of monoid elements. -/
def mk (a b : M) : MonoidCompletion M :=
  AddLocalization.mk a ⟨b, AddSubmonoid.mem_top b⟩

abbrev of : M →+ MonoidCompletion M :=
  Algebra.GrothendieckAddGroup.of

noncomputable def lift (h : M →+ A) : MonoidCompletion M →+ A :=
  Algebra.GrothendieckAddGroup.lift h

def mkType := ∀ {M : Type u} [AddCommMonoid M], M → M → MonoidCompletion M

def ofType := ∀ {M : Type u} [AddCommMonoid M], M →+ MonoidCompletion M

def liftType :=
  ∀ {M : Type u} [AddCommMonoid M] {A : Type v} [AddCommGroup A],
    (M →+ A) → MonoidCompletion M →+ A

def ExistsMk : Prop :=
  ∀ {M : Type u} [AddCommMonoid M] (x : MonoidCompletion M), ∃ a b : M, x = mk a b

def MkEqMkIff : Prop :=
  ∀ {M : Type u} [AddCommMonoid M] {a b c d : M},
    mk a b = mk c d ↔ ∃ t : M, a + d + t = b + c + t

def MkZeroZero : Prop :=
  ∀ {M : Type u} [AddCommMonoid M], mk (0 : M) 0 = 0

def MkAddMk : Prop :=
  ∀ {M : Type u} [AddCommMonoid M] (a b c d : M),
    mk a b + mk c d = mk (a + c) (b + d)

def NegMk : Prop :=
  ∀ {M : Type u} [AddCommMonoid M] (a b : M), -mk a b = mk b a

def OfEqMk : Prop :=
  ∀ {M : Type u} [AddCommMonoid M] (a : M), of a = mk a 0

def OfEqOfIff : Prop :=
  ∀ {M : Type u} [AddCommMonoid M] {a b : M}, of a = of b ↔ ∃ t : M, a + t = b + t

def MkEqSub : Prop :=
  ∀ {M : Type u} [AddCommMonoid M] (a b : M), mk a b = of a - of b

def LiftMk : Prop :=
  ∀ {M : Type u} [AddCommMonoid M] {A : Type v} [AddCommGroup A]
    (h : M →+ A) (a b : M), lift h (mk a b) = h a - h b

def LiftCompOf : Prop :=
  ∀ {M : Type u} [AddCommMonoid M] {A : Type v} [AddCommGroup A]
    (h : M →+ A), (lift h).comp of = h

def LiftUnique : Prop :=
  ∀ {M : Type u} [AddCommMonoid M] {A : Type v} [AddCommGroup A]
    (h : M →+ A) (f : MonoidCompletion M →+ A), f.comp of = h → f = lift h

def OfInjectiveIff : Prop :=
  ∀ {M : Type u} [AddCommMonoid M],
    Function.Injective (of (M := M)) ↔ IsCancelAdd M

end MonoidCompletion
end Specs.KTheoryFoundations
