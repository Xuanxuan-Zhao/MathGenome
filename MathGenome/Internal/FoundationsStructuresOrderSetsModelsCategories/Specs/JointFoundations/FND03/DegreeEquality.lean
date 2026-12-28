import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.OneDegree

namespace JointFoundations.FND03.Valued.Laws
universe u v

def degreeEquality : Prop :=
  ∀ {K : Type u} [Field K]
    {F H : Type v} [Field F] [Field H] [Algebra K F] [Algebra F H]
    {A : ValuationSubring K} {B : ValuationSubring F} {C : ValuationSubring H}
    (i : IsValuedEmbedding A B (algebraMap K F)),
    Henselian A → Defectless A → ValuedFunctionField i →
    NoTranscendenceDefect i → IsHenselization.{v,v,v} B C → Defectless C

end JointFoundations.FND03.Valued.Laws
