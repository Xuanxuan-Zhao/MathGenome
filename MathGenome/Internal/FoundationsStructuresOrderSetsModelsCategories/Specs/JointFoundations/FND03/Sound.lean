import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Hilbert

open FirstOrder FirstOrder.Language
universe u v w

namespace JointFoundations.FND03
variable {L : Language.{u,v}} {T : L.Theory}

/-- Count every conclusion, including intermediate lines, and also the raw
scheme data, even where a substitution discards its argument. -/
def HilbertTree.usedSymbols : ∀ {p : NamedFormula L}, HilbertTree T p → Set L.Symbols
  | p, d => ↑(formulaSymbols p) ∪ match d with
    | .premise s _ => ↑(formulaSymbols s)
    | .taut _ f _ => ⋃ i, (formulaSymbols (f i) : Set L.Symbols)
    | .inst _ a t => ↑(formulaSymbols a) ∪ ↑(termSymbols t)
    | .dist _ a b _ => ↑(formulaSymbols a) ∪ ↑(formulaSymbols b)
    | .refl t => ↑(termSymbols t)
    | .replace _ a s t => ↑(formulaSymbols a) ∪ ↑(termSymbols s) ∪ ↑(termSymbols t)
    | .mp e f => e.usedSymbols ∪ f.usedSymbols
    | .gen _ e => e.usedSymbols

open scoped Classical in
noncomputable def HilbertTree.premises : ∀ {p : NamedFormula L}, HilbertTree T p → Finset L.Sentence
  | _, .premise s _ => {s}
  | _, .mp e f => e.premises ∪ f.premises
  | _, .gen _ e => e.premises
  | _, _ => ∅

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def treeSupport_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {p : NamedFormula L} (d : HilbertTree T p),
    d.usedSymbols.Finite ∧ (d.premises : L.Theory) ⊆ T ∧
      ∀ U : L.Theory, (d.premises : L.Theory) ⊆ U → Hilbert.Derives U p

def derivesSound_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {p : NamedFormula L},
    Hilbert.Derives T p → ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
      (s : ℕ → M), p.Realize s

def provesSound_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {p : L.Sentence},
    Hilbert.Proves T p → ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T], M ⊨ p

end Specs.JointFoundations.FND03
