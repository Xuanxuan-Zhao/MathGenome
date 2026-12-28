import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Padic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Laurent
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuedSyntax
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SortedLogic

namespace JointFoundations.FND03
open Sorted ValuedSyntax Valued

def largePrimeType : Prop :=
  ∀ φ : Sentence (signature true),
    {p : ℕ | ∃ hp : Fact p.Prime,
      letI := hp
      ∃ (hq : IsAngularComponent (PAdic.integers p) (PAdic.angular p))
        (ht : IsAngularComponent (Laurent.ringOfIntegers (ZMod p)) Laurent.angular),
        ¬ (Holds (denefPas (PAdic.integers p) ⟨PAdic.angular p, hq⟩) φ (fun j => j.elim) ↔
           Holds (denefPas (Laurent.ringOfIntegers (ZMod p)) ⟨Laurent.angular, ht⟩)
             φ (fun j => j.elim))}.Finite

end JointFoundations.FND03
