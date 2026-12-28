import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Condensation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorCardinal

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Truth JointFoundations.FND02.Core.Constructible
open JointFoundations.FND02.Core.Absolute JointFoundations.FND02.Codes
namespace Specs.JointFoundations.FND02

def constructibleGCH_type : Prop :=
  ∃ (P : Programs) (F : Finset L.Sentence), (F : L.Theory) ⊆ ZF ∧
    ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
      (∃ o, Omega.leastInductive E o ∧ ∃ D : Machine E o,
        D.Laws ∧ D.represents P ∧ D.codeSets) ∧
      let K := {x : M | satisfies E (inL P ()) (fun _ => x)}
      innerModel E ZF K ∧ ∃ h : Nonempty K,
        letI := h
        let I := sub E K
        Condensation.Selected I P F ∧ satisfies I choiceAx default ∧
        satisfies I GCH default ∧
        ∀ o k : K, Omega.leastInductive I o → isInitial I k → setIncl I o k →
          ∃ l m : K, isSuccessorCardinal I k l ∧ level I P false false k l m ∧
            ∀ a : K, setIncl I a k → I a m

end Specs.JointFoundations.FND02
