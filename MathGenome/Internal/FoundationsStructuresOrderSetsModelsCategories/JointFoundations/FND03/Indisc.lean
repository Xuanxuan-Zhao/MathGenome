import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Types

open FirstOrder FirstOrder.Language
universe u v w t i j

namespace JointFoundations.FND03

/-- Concatenate the selected tuples, retaining both coordinate labels. -/
def subtuple {M : Type w} {α : Type t} {I : Type i} {n : ℕ}
    (s : I → α → M) (x : Fin n → I) (p : Fin n × α) : M :=
  s (x p.1) p.2

section
variable (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {α : Type t} {I : Type i} [LinearOrder I] (s : I → α → M)

/-- Increasing lists of equal length have equal complete types over A.
Distinctness of the entries of s is a separate condition. -/
def IsIndiscernibleOver : Prop :=
  ∀ (n : ℕ) (x y : Fin n → I), StrictMono x → StrictMono y →
    (namedTheory L A).typeOf (subtuple s x) =
    (namedTheory L A).typeOf (subtuple s y)

variable {J : Type j} [LinearOrder J] (r : J → α → M)

/-- The new sequence r preserves the increasing types of s. Each length used
in r must occur in s, automatically the case for an infinite original. -/
def IsStretchOver : Prop :=
  ∀ (n : ℕ) (y : Fin n → J), StrictMono y →
    (∃ x : Fin n → I, StrictMono x) ∧
    ∀ x : Fin n → I, StrictMono x →
      (namedTheory L A).typeOf (subtuple r y) =
      (namedTheory L A).typeOf (subtuple s x)

end

/-- Every finite list of signed conditions on an increasing subtuple of r
holds together on one increasing subtuple of s. True denotes a positive sign. -/
def IsFinitelyBasedOver (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {α : Type t} {I : Type i} [LinearOrder I] (s : I → α → M)
    {J : Type j} [LinearOrder J] (r : J → α → M) : Prop :=
  ∀ (n : ℕ) (y : Fin n → J), StrictMono y →
    ∀ Δ : List (L[[A]].Formula (Fin n × α) × Bool),
      (∀ d ∈ Δ, d.1.Realize (subtuple r y) ↔ d.2 = true) →
      ∃ x : Fin n → I, StrictMono x ∧
        ∀ d ∈ Δ, d.1.Realize (subtuple s x) ↔ d.2 = true

end JointFoundations.FND03
