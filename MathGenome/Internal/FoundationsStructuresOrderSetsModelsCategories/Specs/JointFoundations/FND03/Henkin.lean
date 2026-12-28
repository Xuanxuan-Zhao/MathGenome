import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Deduction

open FirstOrder FirstOrder.Language JointFoundations.FND03.Hilbert
universe u v

namespace Specs.JointFoundations.FND03

def henkinExtension_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory}, Consistent T →
    ∃ (ι : Type (max u v)) (_ : Nonempty ι) (H : L[[ι]].Theory),
      (L.lhomWithConstants ι).onTheory T ⊆ H ∧ Consistent H ∧ Henkin H ∧
      (∀ s : L[[ι]].Sentence, s ∈ H ∨ s.not ∈ H) ∧
      (∀ s : L[[ι]].Sentence, Proves H s → s ∈ H)

end Specs.JointFoundations.FND03
