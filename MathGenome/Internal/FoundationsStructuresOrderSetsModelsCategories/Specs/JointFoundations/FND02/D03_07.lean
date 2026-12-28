import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SymmetricModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CohenSymmetry
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CountableChoiceInjection

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.Symmetry JointFoundations.FND02.Core.CohenSymmetry
namespace Specs.JointFoundations.FND02.D03_07
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

def symmetricExtensions_type : Prop :=
  SymmetricModel.actual_type.{u} ∧
  ∃ (N : Names.Codes) (c : ClassRec.Rel 1), laws (M := ZFSet.{u}) Vmem N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
      satisfies (B M) choiceAx default →
      (∃ o z a b X B' P R, setup (B M) o z a b X B' P R) ∧
      ∀ o z a b X B' P R : ↥M, setup (B M) o z a b X B' P R →
        isForcing Vmem P.val R.val z.val ∧
        ∃ D F y, built (B M) N c o z a P R D F y ∧ laws (B M) N ∧
        ∀ G, isGeneric Vmem M P.val R.val G →
          ∃ W U : ZFSet.{u},
            (∀ t, t ∈ W ↔ ∃ x : ↥M, HS (B M) c P D F x ∧ val Vmem N G x.val t) ∧
            (∀ t, t ∈ U ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x t) ∧
            transSet Vmem W ∧ M ⊆ W ∧ W ⊆ U ∧
            (∀ t, isOrdSet Vmem t → (t ∈ W ↔ t ∈ M) ∧ (t ∈ U ↔ t ∈ M)) ∧
            ∃ _ : Nonempty ↥W, modelsZF (B W) ∧
              (¬ satisfies (B W) countableChoiceAx default) ∧
              (¬ satisfies (B W) choiceAx default) ∧
              ∃ i Y : ↥W, i.val = o.val ∧ val Vmem N G y.val Y.val ∧ result (B W) i Y ∧
                ∀ t, t ∈ Y.val ↔ ∃ j ∈ o.val, ∀ n, n ∈ t ↔
                  n ∈ o.val ∧ ∃ p ∈ G, hasBit Vmem p j n a.val

def consistency_type : Prop :=
  Core.Con ZFC → Core.Con (insert countableChoiceAx.not ZF)
end Specs.JointFoundations.FND02.D03_07
