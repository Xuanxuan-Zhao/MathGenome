import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ExtensionReplacement

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
namespace Specs.JointFoundations.FND02

def preserves (N : Names.Codes) (T : L.Theory) (M : ZFSet.{u}) [Nonempty ↥M] :=
  extensionFacts N M ∧
  ∀ (P R : ↥M) (o G : ZFSet.{u}), isForcing Vmem P.val R.val o →
    isGeneric Vmem M P.val R.val G →
    ∀ (W : ZFSet.{u}) [Nonempty ↥W],
      (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y) →
      (∀ σ ∈ T, satisfies (inner Vmem W) σ default) ∧
      (satisfies (inner Vmem M) choiceAx default → satisfies (inner Vmem W) choiceAx default)

def extensionTheorem_type : Prop :=
  ∃ N : Names.Codes, laws (M := ZFSet.{u}) Vmem N ∧
    (∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      modelsZF (inner Vmem M) → preserves N ZF M) ∧
    ∀ T : Finset L.Sentence, (T : L.Theory) ⊆ ZF →
      ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ ZF ∧
        ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
          (∀ σ ∈ S, satisfies (inner Vmem M) σ default) → preserves N T M

end Specs.JointFoundations.FND02
