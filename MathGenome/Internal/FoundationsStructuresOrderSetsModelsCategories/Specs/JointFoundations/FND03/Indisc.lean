import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Types

open FirstOrder FirstOrder.Language JointFoundations.FND03
universe u v w t i j

namespace Specs.JointFoundations.FND03

/- Both sequences are viewed in the common ambient structure. Each variable
is labelled by a position in the increasing list and a tuple coordinate.
Take α = Unit for elements and α = Fin k for k-tuples. -/

def IsIndiscernibleOver_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {α : Type t} {I : Type i} [LinearOrder I] (s : I → α → M), Prop

def IsIndiscernibleOver_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {α : Type t} {I : Type i} [LinearOrder I] (s : I → α → M) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → I), StrictMono x → StrictMono y →
    (namedTheory L A).typeOf (fun p : Fin n × α => s (x p.1) p.2) =
    (namedTheory L A).typeOf (fun p : Fin n × α => s (y p.1) p.2)

def IsStretchOver_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {α : Type t} {I : Type i} [LinearOrder I] (s : I → α → M)
    {J : Type j} [LinearOrder J] (r : J → α → M), Prop

def IsStretchOver_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {α : Type t} {I : Type i} [LinearOrder I] (s : I → α → M)
    {J : Type j} [LinearOrder J] (r : J → α → M) : Prop :=
  ∀ (n : ℕ) (y : Fin n → J), StrictMono y →
    (∃ x : Fin n → I, StrictMono x) ∧
    ∀ x : Fin n → I, StrictMono x →
      (namedTheory L A).typeOf (fun p : Fin n × α => r (y p.1) p.2) =
      (namedTheory L A).typeOf (fun p : Fin n × α => s (x p.1) p.2)

def IsFinitelyBasedOver_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {α : Type t} {I : Type i} [LinearOrder I] (s : I → α → M)
    {J : Type j} [LinearOrder J] (r : J → α → M), Prop

def IsFinitelyBasedOver_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {α : Type t} {I : Type i} [LinearOrder I] (s : I → α → M)
    {J : Type j} [LinearOrder J] (r : J → α → M) : Prop :=
  ∀ (n : ℕ) (y : Fin n → J), StrictMono y →
    ∀ Δ : List (L[[A]].Formula (Fin n × α) × Bool),
      (∀ d ∈ Δ, d.1.Realize (fun p => r (y p.1) p.2) ↔ d.2 = true) →
      ∃ x : Fin n → I, StrictMono x ∧
        ∀ d ∈ Δ, d.1.Realize (fun p => s (x p.1) p.2) ↔ d.2 = true

end Specs.JointFoundations.FND03
