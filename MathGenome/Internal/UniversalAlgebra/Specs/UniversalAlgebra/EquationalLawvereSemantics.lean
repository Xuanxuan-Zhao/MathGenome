import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.PresentedTheoryModels
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.PresentationOfLawvereTheory

universe s v

namespace UniversalAlgebra.EquationalLawvereSemanticsSpec

/-- F03 combines the equivalence over Set for every contextual presentation
with the presentation of every single-sorted Lawvere theory by an isomorphism
fixing arities and preserving the pure arrows of `J`. -/
def Result : Prop :=
  PresentedTheoryModelsSpec.ModelEquivalence.{s, v} ∧
    PresentationOfLawvereTheorySpec.Presents.{s}

end UniversalAlgebra.EquationalLawvereSemanticsSpec
