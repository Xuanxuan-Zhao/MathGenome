import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Hilbert

open FirstOrder FirstOrder.Language JointFoundations.FND03
universe u v w

namespace JointFoundations.FND03

/-- Replace the extra constants by named variables, retaining bound levels. -/
def replaceConstants {L : Language.{u,v}} {ι : Type w} (f : ι → ℕ)
    (p : NamedFormula L[[ι]]) : NamedFormula L :=
  Formula.relabel (Sum.elim f id) (BoundedFormula.constantsVarsEquiv p)

end JointFoundations.FND03

namespace Specs.JointFoundations.FND03
open JointFoundations.FND03.Hilbert

def deduction_type : Prop := ∀ {L : Language.{u,v}} {T : L.Theory}
    (s : L.Sentence) {p : NamedFormula L},
    Derives (insert s T) p → Derives T ((asNamed s).imp p)

def universalMono_type : Prop := ∀ {L : Language.{u,v}} {T : L.Theory}
    (x : ℕ) {p q : NamedFormula L}, Derives T (p.imp q) →
    Derives T ((forallName x p).imp (forallName x q))

def freshReplacement_type : Prop := ∀ {L : Language.{u,v}} {ι : Type w} {T : L.Theory}
    {p : NamedFormula L[[ι]]}, HilbertTree ((L.lhomWithConstants ι).onTheory T) p →
    ∃ N : ℕ, ∀ f : ι → ℕ, (∀ i, N ≤ f i) → Derives T (replaceConstants f p)

def consistentConstants_type : Prop := ∀ {L : Language.{u,v}} (ι : Type w)
    {T : L.Theory}, Consistent T → Consistent ((L.lhomWithConstants ι).onTheory T)

def consistentWitness_type : Prop := ∀ {L : Language.{u,v}} {ι : Type w}
    (i : ι) {T : L.Theory} (p : L.BoundedFormula Empty 1), Consistent T →
    Consistent (insert (witnessAxiom ((L.lhomWithConstants ι).onBoundedFormula p) (L.con i))
      ((L.lhomWithConstants ι).onTheory T))

end Specs.JointFoundations.FND03
