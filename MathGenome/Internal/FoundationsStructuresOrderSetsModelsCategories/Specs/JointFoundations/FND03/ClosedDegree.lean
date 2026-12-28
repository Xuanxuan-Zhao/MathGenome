import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.FiniteRankDegree

namespace JointFoundations.FND03.Valued.Laws
universe u v

def closedDegree : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K]
    {F H : Type v} [Field F] [Field H] [Algebra K F] [Algebra F H]
    {A : ValuationSubring K} {B : ValuationSubring F} {C : ValuationSubring H}
    (i : IsValuedEmbedding A B (algebraMap K F)) (t : F),
    IntermediateField.adjoin K {t} = ⊤ →
    (ValueTranscendental i t ∨ ResidueTranscendental i t) →
    IsHenselization.{v,v,v} B C → Defectless C

end JointFoundations.FND03.Valued.Laws
