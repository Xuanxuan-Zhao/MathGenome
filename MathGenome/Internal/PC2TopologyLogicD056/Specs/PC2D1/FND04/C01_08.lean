import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Expansion
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BooleanLK
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Deductions

namespace PC2D1.FND04.Herbrand
open FirstOrder FOL Expansion BooleanLK Deductions
universe u v
variable {L : Language.{u,v}}

def Existential : Pure L → Prop
  | .ex _ A => Existential A
  | A => qf A = true

def Success [DecidableEq (Pure L)] (l : List (Pure L)) :=
  (completed l).Nonempty ∧ Valid ∅ (completed l)

/-- Ground terms over L with extra nullary letters C are trees L.Term C.
For Empty there are no extra leaves. For Unit the single new constant is
printed as free parameter 0. The root is closed and instantiation avoids
capture, so this name is reserved exclusively for that constant. -/
inductive Ground (C : Type) (F : Pure L) : List (Pure L) → Type (max u v) where
  | start (closed : F.fv = ∅) (pre : Existential F) : Ground C F [F]
  | ex {l x A} (prev : Ground C F l) (principal : Formula.ex x A ∈ l)
      (t : L.Term C) : Ground C F (A.inst x (t.relabel fun _ => 0) :: l)

def GroundSuccess [DecidableEq (Pure L)] (C : Type) (F : Pure L) :=
  ∃ l, Nonempty (Ground C F l) ∧ Success l

namespace Expected
def ordered : Prop := ∀ {L : Language.{u,v}} {F : Pure L} [DecidableEq (Pure L)],
  F.fv = ∅ → Prenex F → (Derives true ∅ F ↔
    ∃ I l S, Nonempty (Ordered F I l S) ∧ Success l)

def ground : Prop := ∀ {L : Language.{u,v}} {F : Pure L} [DecidableEq (Pure L)],
  F.fv = ∅ → Existential F → Nonempty (L.Term Empty) →
    (Derives true ∅ F ↔ GroundSuccess Empty F)

def adjoin : Prop := ∀ {L : Language.{u,v}} {F : Pure L} [DecidableEq (Pure L)],
  F.fv = ∅ → Existential F → (Derives true ∅ F ↔ GroundSuccess Unit F)
end Expected
end PC2D1.FND04.Herbrand
