import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ExtensionBasic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_05

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
namespace Specs.JointFoundations.FND02

def replacementResult (N : Names.Codes) {n : ℕ} (φ : ClassRec.Rel n)
    (M : ZFSet.{u}) [Nonempty ↥M] :=
  extensionFacts N M ∧
  ∀ (P R : ↥M) (o G : ZFSet.{u}), isForcing Vmem P.val R.val o →
    isGeneric Vmem M P.val R.val G →
    ∀ (W : ZFSet.{u}) [Nonempty ↥W],
      (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y) →
      let E := inner Vmem W
      satisfies E (replacement φ) default ∧
      ∀ (v : Fin n → ↥W) (a : ↥W),
        (∀ x, E x a → ∃ y, instanceRel E φ v x y) →
        ∃ b, ∀ x, E x a → ∃ y, E y b ∧ instanceRel E φ v x y

def extensionReplacement_type : Prop :=
  ∃ N : Names.Codes, laws (M := ZFSet.{u}) Vmem N ∧
    ∀ {n : ℕ} (φ : ClassRec.Rel n), ∃ S : Finset L.Sentence,
      (S : L.Theory) ⊆ ZF ∧ ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
        (modelsZF (inner Vmem M) → replacementResult N φ M) ∧
        ((∀ σ ∈ S, satisfies (inner Vmem M) σ default) → replacementResult N φ M)

end Specs.JointFoundations.FND02
