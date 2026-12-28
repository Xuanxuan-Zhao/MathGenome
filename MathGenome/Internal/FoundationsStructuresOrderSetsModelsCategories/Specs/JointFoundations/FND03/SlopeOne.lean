import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Slope

namespace JointFoundations.FND03.Valued.Laws
open Polynomial RankOne
universe u

def slope_one : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)), AlgebraicallyMaximal A →
    Immediate h → IsRankOne (Gamma A) → ∀ (r : Gamma B →+o ℝ), StrictMono r →
    ∀ x : L, GeneratedHensel B K x → OutsideCompletion B K x →
    ∀ y : L, OutsideCompletion B K y →
    ∀ (f : K[X]) (d : K), Above B r (y - aeval x f) (cutValue B r K y) →
      SlopeData B x f 1 d → GeneratedHensel B K y

end JointFoundations.FND03.Valued.Laws
