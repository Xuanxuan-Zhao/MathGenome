import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ScottRepresentatives
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Relativize

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

/-- The domain is exactly the range of the Scott assignment. Coordinate
values are constrained only on I. Properness already implies I is inhabited. -/
def classLos_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
    (∀ σ ∈ Core.ZFC, Core.satisfies E σ default) →
    ∀ I U, powerUltrafilter E I U →
    ∀ R S T, Scott.laws E I U R S T →
    let D := {A : M // ∃ f, S f A}
    (∀ {n : ℕ} (p : TupleForm n) (f : Fin n → M) (s : Fin n → D)
      (v : M → Fin n → M), (∀ j, S (f j) (s j).val) →
      (∀ i, E i I → ∀ j, graphValue E (f j) i (v i j)) →
      (truth (fun a b : D => T a.val b.val) p s ↔
        Scott.test E I U (fun i => truth E p (v i)))) ∧
    ∀ a b : D, (∀ c : D, T c.val a.val ↔ T c.val b.val) → a = b

end Specs.JointFoundations.FND02
