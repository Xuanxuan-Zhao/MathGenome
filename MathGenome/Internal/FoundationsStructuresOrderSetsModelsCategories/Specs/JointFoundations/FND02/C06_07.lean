import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CHFragments
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.FragmentTransfer

universe w
open JointFoundations.FND02 JointFoundations.FND03.Hilbert

namespace Specs.JointFoundations.FND02.C06_07

/-- A standard finite support works uniformly in arbitrary ambient copies.
The ground and its generic extension are internal to the copy. -/
def grounds_type : Prop :=
  ∀ Φ : Finset L.Sentence, (Φ : L.Theory) ⊆ Core.ZFC → ∀ positive : Bool,
    ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ Core.ZFC ∧
      ∀ {A : Type w} [Nonempty A] (E : A → A → Prop),
        (∀ σ ∈ Core.ZFC, Core.satisfies E σ default) →
        ∃ U, CHFragments.groundFor E T U ∧ CHFragments.outcome E Φ positive U

def relativeConsistency_type : Prop :=
  Core.Con Core.ZFC →
    Core.Con (insert Core.CH Core.ZFC) ∧ Core.Con (insert Core.CH.not Core.ZFC)

def equivalence_type : Prop :=
  (Core.Con (insert Core.CH Core.ZFC) ∧ Core.Con (insert Core.CH.not Core.ZFC)) ↔
    (¬ Proves Core.ZFC Core.CH) ∧ (¬ Proves Core.ZFC Core.CH.not)

def independence_type : Prop :=
  Core.Con Core.ZFC → (¬ Proves Core.ZFC Core.CH) ∧ (¬ Proves Core.ZFC Core.CH.not)

end Specs.JointFoundations.FND02.C06_07
