import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TameAxioms

noncomputable section
namespace JointFoundations.FND03.Valued
open ValuedSyntax VFSort Sorted Interpret RingTranslation
universe u v

def sidePredicates : Selection (signature false) :=
  fun _ a => {q | ((∀ j, a j = residueField) ∧ Pure residueField q) ∨
    ((∀ j, a j = group) ∧ Pure group q)}

def inducedSortedMap {K : Type u} [Field K] {L : Type v} [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}
    (i : IsValuedEmbedding A B f) : Sorted.Map (threeSorted A) (threeSorted B)
  | field => f
  | residueField => residueMap i
  | group => WithTop.map (valueMap i)

def Laws.tameInclusion : Prop :=
  ∀ {K L : Type u} [Field K] [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}
    (i : IsValuedEmbedding A B f) (p : ℕ) [Fact p.Prime] [CharP (Residue B) p],
    Tame A → Tame B →
    letI := orderedModel (Gamma A)
    letI := orderedModel (Gamma B)
    letI := pureModel (Residue A)
    letI := pureModel (Residue B)
    letI := divStructure A
    letI := divStructure B
    Preserves orderedGroup (valueMap i) → Preserves pureRing (residueMap i) →
    Preserves divLanguage f ∧ Elementary (inducedSortedMap i) ∧
      Elementary (M := expand sidePredicates (threeSorted A))
        (N := expand sidePredicates (threeSorted B)) (inducedSortedMap i)

end JointFoundations.FND03.Valued
