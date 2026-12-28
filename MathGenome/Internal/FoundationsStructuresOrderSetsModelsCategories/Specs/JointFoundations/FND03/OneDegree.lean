import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ClosedDegree

namespace JointFoundations.FND03.Valued.Laws
universe u v

def oneDegree : Prop :=
  ∀ {K : Type u} [Field K]
    {F H : Type v} [Field F] [Field H] [Algebra K F] [Algebra F H]
    {A : ValuationSubring K} {B : ValuationSubring F} {C : ValuationSubring H},
    Henselian A → Defectless A → ∀
    (i : IsValuedEmbedding A B (algebraMap K F)) (t : F),
    IntermediateField.adjoin K {t} = ⊤ →
    (ValueTranscendental i t ∨ ResidueTranscendental i t) →
    IsHenselization.{v,v,v} B C → Defectless C

end JointFoundations.FND03.Valued.Laws
