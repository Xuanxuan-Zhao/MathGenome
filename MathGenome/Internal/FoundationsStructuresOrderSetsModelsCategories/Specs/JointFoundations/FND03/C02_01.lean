import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Hilbert
import Mathlib.ModelTheory.Satisfiability

open FirstOrder FirstOrder.Language JointFoundations.FND03.Hilbert
universe u v

namespace Specs.JointFoundations.FND03

/-- Sentence consequence extends to models of any size via
`Theory.ModelsBoundedFormula.realize_sentence`. -/
def strongCompleteness_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory) (s : L.Sentence), Proves T s ↔ T ⊨ᵇ s

def consistent_iff_isSatisfiable_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory), Consistent T ↔ T.IsSatisfiable

end Specs.JointFoundations.FND03
