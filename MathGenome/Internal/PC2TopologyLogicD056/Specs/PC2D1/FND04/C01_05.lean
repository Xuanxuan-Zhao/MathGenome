import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Trace
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.EqualityAxioms

namespace PC2D1.FND04.C01_05
open FirstOrder FOL Sequents Trace EqualityAxioms Deductions
universe u v

def Analytic {L : Language.{u,v}} [DecidableEq (Pure L)]
    (k : Bool) (Γ : Finset (Pure L)) (A : Pure L) : Prop :=
  match k with
  | false => ∃ p : LJFree Γ A, throughoutLJ (Below Γ {A}) p
  | true => ∃ p : LKFree Γ {A}, throughoutLK (Below Γ {A}) p

/-- A finite selection suffices and any further hypotheses may be displayed. -/
def Supported {L : Language.{u,v}} [DecidableEq (Pure L)]
    (k : Bool) (S : Set (Pure L)) (A : Pure L) : Prop :=
  ∃ H : Finset (Pure L), ↑H ⊆ S ∧ ∀ Γ, H ⊆ Γ → Analytic k Γ A

namespace Expected
def analyticK : Prop := Trace.Expected.lk.{u,v}
def analyticJ : Prop := Trace.Expected.lj.{u,v}

def consistent : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)],
  (¬ Nonempty (LK (L := L) true ∅ {.bot})) ∧
  (¬ Nonempty (LJ (L := L) true ∅ .bot)) ∧
  ∀ k, ¬ Derives (L := L) (e := false) k ∅ .bot

def retain : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {k : Bool} {Γ : Finset (Pure L)} {A},
    Derives k ↑Γ A → Analytic k Γ A

def theory : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {k : Bool} {S T : Set (Pure L)} {A},
    Derives k (S ∪ instances T) A → Supported k (S ∪ close '' T) A

def equality : Prop := ∀ {L : Language.{u,v}} [DecidableEq (EF L)]
    {k : Bool} {S T : Set (WithEq L)} {A},
    Derives k (S ∪ instances T) A →
    Supported k (tr '' (S ∪ close '' T) ∪ axioms L) (tr A)

def extension : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (k : Bool),
    Derives (L := L) (e := false) k {.bot} .bot ∧ Analytic (L := L) k {.bot} .bot
end Expected
end PC2D1.FND04.C01_05
