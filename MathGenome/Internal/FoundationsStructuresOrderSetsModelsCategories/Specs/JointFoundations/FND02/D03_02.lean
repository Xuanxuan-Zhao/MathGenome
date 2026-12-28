import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureTrace
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Scott
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureGCHAbove
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureGCHBelow

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Constructible JointFoundations.FND02.Core.Truth
open JointFoundations.FND02.Codes JointFoundations.FND02.Core.Absolute

namespace Specs.JointFoundations.FND02

def measurableNotConstructible_type : Prop :=
  ∃ P : Programs, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (∃ o, Omega.leastInductive E o ∧ ∃ D : Machine E o,
      D.Laws ∧ D.represents P ∧ D.codeSets) ∧
    ((∃ κ, measurableCardinal E κ) → ¬ satisfies E (vEqualsL P) default)

def normalMeasureInnerGCH_type : Prop :=
  ∃ P : Programs, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (∀ o, Omega.leastInductive E o → ∃ D : Machine E o,
      D.Laws ∧ D.represents P ∧ D.codeSets) ∧
    ∀ κ U, normalMeasure E κ U →
    let K := {x | ∃ i m, level E P false true U i m ∧ E x m}
    innerModel E ZFC K ∧ ∃ k t : K, k.val = κ ∧
      (∀ x, E x t.val ↔ E x U ∧ x ∈ K) ∧
      ∀ [Nonempty K], normalMeasure (sub E K) k t ∧ inside E K GCH default

end Specs.JointFoundations.FND02
