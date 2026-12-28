import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LocalTest

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.ForcingSyntax
namespace Specs.JointFoundations.FND02.Decisions
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

variable {A : Type w} [Nonempty A] (E : A → A → Prop)
  (C : Atomic.Codes) (N : Names.Codes)

def forced (φ : TupleForm 3) (P R f a b p : A) :=
  forces E C P R Set.univ ![f,a,b] (parse φ) Fin.elim0 p

def decisions (P R p b : A) (D : A → A → Prop) :=
  Atomic.denseAt E P R (fun r => ∃ y, E y b ∧ D r y) p ∧
  ∀ q, E q P → stronger E R q p → ∀ r, E r P → stronger E R r p →
    ∀ y z, D q y → D r z → y ≠ z → incompatible E P R q r

/-- The second argument of the membership and equality formulas is unused.
For these formulas one can always take a = P and x = o. -/
def rule (φ ψ : TupleForm 3) :=
  ∀ P R o p f a b x ca cb cx : A, isForcing E P R o → E p P → isName E P f →
    E x a → check E N o a ca → check E N o b cb → check E N o x cx →
    forced E C φ P R f ca cb p →
    decisions E P R p b (fun r y => ∃ cy, check E N o y cy ∧ forced E C ψ P R f cx cy r)

def mapping : TupleForm 3 := mapEntry 1 2 0
def valueAt : TupleForm 3 := Core.eval 0 1 2
def belongs : TupleForm 3 := Core.mem 0 2
def equals : TupleForm 3 := Core.eq 0 2

def result :=
  laws E N ∧ (∀ P R, Atomic.clauses E C P R) ∧
  rule E C N mapping valueAt ∧ rule E C N belongs equals

def supported (Q : ∀ (M : ZFSet.{u}) [Nonempty ↥M], Prop) :=
  ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ ZF ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      (∀ σ ∈ S, satisfies (inner Vmem M) σ default) → Q M

def ordinalDecisions_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes),
    result (A := ZFSet.{u}) Vmem C N ∧
    supported.{u} (fun M _ => result (inner Vmem M) C N ∧ absolute Vmem N M) ∧
    ∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
      supported.{u} (fun M _ => extensionFacts N M ∧ forcingConclusion C N φ f M)

end Specs.JointFoundations.FND02.Decisions
