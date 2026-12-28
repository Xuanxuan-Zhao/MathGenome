import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_04

universe w
namespace JointFoundations.FND02.Core.Condensation
open Constructible Absolute Truth
variable {M : Type w} [Nonempty M] (E : M → M → Prop) (P : Programs)
  (F : Finset L.Sentence)

def Selected :=
  ∀ γ, isOrdSet E γ → ∃ θ t, E γ θ ∧ isOrdSet E θ ∧ OrdinalRec.limitAt E θ ∧
    level E P false false γ θ t ∧
    (∃ h : Nonempty ↥{x | E x t},
      letI := h
      let R := sub E {x | E x t}
      Models R F ∧ Agreement E {x | E x t} P ∧
      satisfies R (vEqualsL P) default ∧
      (∀ i, isOrdSet R i → ∃ j, isOrdSet R j ∧ R i j) ∧
      ∀ x, ∃ i m, level R P false false x i m ∧ R x m) ∧
    ∀ X, elementaryMembership E P X t →
      ∃ B f δ, graphOn E f X ∧
        Collapse.iso E (fun x => E x X) E (fun z => E z B) (graphValue E f) ∧
        height E B δ ∧ isOrdSet E δ ∧ OrdinalRec.limitAt E δ ∧
        (∀ j, E j δ ↔ ∃ i, E i X ∧ E i θ ∧ graphValue E f i j) ∧
        level E P false false γ δ B ∧
        (∀ i, E i δ → ∃ m, level E P false false γ i m ∧ E m B ∧ setIncl E m B) ∧
        ∀ x, E x B ↔ ∃ i, E i δ ∧ ∃ m, level E P false false γ i m ∧ E x m

end JointFoundations.FND02.Core.Condensation

open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Constructible JointFoundations.FND02.Core.Absolute
open JointFoundations.FND02.Core.Truth JointFoundations.FND02.Codes
namespace Specs.JointFoundations.FND02

def condensation_type : Prop :=
  ∃ (P : Programs) (F : Finset L.Sentence), (F : L.Theory) ⊆ ZF ∧
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (∃ o, Omega.leastInductive E o ∧ ∃ D : Machine E o,
      D.Laws ∧ D.represents P ∧ D.codeSets) ∧
    (∀ (S : Set M) [Nonempty S], Down E S → Models (sub E S) F → Agreement E S P) ∧
    Condensation.Selected E P F ∧
    let K := {x : M | satisfies E (inL P ()) (fun _ => x)}
    innerModel E ZF K ∧ ∃ h : Nonempty K, @Condensation.Selected K h (sub E K) P F

end Specs.JointFoundations.FND02
