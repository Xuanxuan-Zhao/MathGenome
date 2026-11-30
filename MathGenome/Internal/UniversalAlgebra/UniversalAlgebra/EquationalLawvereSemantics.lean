import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.EquationalLawvereSemantics
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.PresentedTheoryModels
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.PresentationOfLawvereTheory

universe s v

namespace UniversalAlgebra

/-- Equational Set-algebras agree over Set with the models of their presented
theory, and every single-sorted Lawvere theory has such a presentation. -/
theorem equational_lawvere_semantics : EquationalLawvereSemanticsSpec.Result.{s, v} :=
  ⟨PresentedTheoryModels.model_equivalence, PresentationOfLawvereTheory.exists_presentation⟩

end UniversalAlgebra
