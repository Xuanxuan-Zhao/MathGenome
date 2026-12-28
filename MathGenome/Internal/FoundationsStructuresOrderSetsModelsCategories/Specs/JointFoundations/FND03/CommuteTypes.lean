import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImaginaryTransport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.NoOrder

open FirstOrder JointFoundations.FND03.Sorted
universe u v w i j
namespace JointFoundations.FND03.Imaginary

variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {X : Type i} {Y : Type j} {x : X → Kind L} {y : Y → Kind L}

abbrev Tuple (M : Type w) [L.Structure M] [Nonempty M] (x : X → Kind L) :=
  Assignment (expansion L M) x

def combine (a : Tuple M x) (b : Tuple M y) : Tuple M (Sum.elim x y)
  | .inl i => a i
  | .inr j => b j

def traceOver {A : Set (Point L M)} (φ : Over A x) : Set (Tuple M x) :=
  {a | φ ∈ tupleType A x a}

/-- Definable sets belonging to a global type, modulo equivalence in M. -/
def traces (p : Set (Over (Set.univ : Set (Point L M)) x)) : Set (Set (Tuple M x)) :=
  traceOver '' p

def matrix {A : Set (Point L M)} (φ : Over A (Sum.elim x y))
    (a : Tuple M x) (b : Tuple M y) := combine a b ∈ traceOver φ

end JointFoundations.FND03.Imaginary

open JointFoundations.FND03.Imaginary
namespace Specs.JointFoundations.FND03.Imaginary

/-- Only the two definitions at the given formula are needed. -/
def commuteTypes_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory}, CompleteWithInfiniteModel_value T → Stable_value T →
  ∀ (M : Language.Theory.ModelType.{u,v,w} T) {X : Type i} {Y : Type j}
    {x : X → Kind L} {y : Y → Kind L} (A : Set (Point L M))
    (p : Set (Over (Set.univ : Set (Point L M)) x))
    (q : Set (Over (Set.univ : Set (Point L M)) y))
    (_hp : complete Set.univ x p) (_hq : complete Set.univ y q) (φ : Over A (Sum.elim x y))
    (dp : Over A y) (dq : Over A x),
    (∀ b, b ∈ traceOver dp ↔ {a | matrix φ a b} ∈ traces p) →
    (∀ a, a ∈ traceOver dq ↔ {b | matrix φ a b} ∈ traces q) →
    (traceOver dp ∈ traces q ↔ traceOver dq ∈ traces p)

end Specs.JointFoundations.FND03.Imaginary
