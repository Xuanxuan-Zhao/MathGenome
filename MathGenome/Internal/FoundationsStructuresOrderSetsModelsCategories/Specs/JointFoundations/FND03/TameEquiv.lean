import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TameInclusion

open FirstOrder FirstOrder.Language
namespace JointFoundations.FND03.Valued.Laws
open ValuedSyntax Interpret RingTranslation
universe u

/-- The equal positive characteristic case of FND03-D06-04. -/
def tameEquiv : Prop :=
  ∀ {K L : Type u} [Field K] [Field L]
    (A : ValuationSubring K) (B : ValuationSubring L)
    (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p],
    Tame A → Tame B →
    letI := divStructure A
    letI := divStructure B
    letI := orderedModel (Gamma A)
    letI := orderedModel (Gamma B)
    letI := pureModel (Residue A)
    letI := pureModel (Residue B)
    (K ≅[divLanguage] L) ↔
      (Gamma A ≅[orderedGroup] Gamma B) ∧ (Residue A ≅[pureRing] Residue B)

end JointFoundations.FND03.Valued.Laws
