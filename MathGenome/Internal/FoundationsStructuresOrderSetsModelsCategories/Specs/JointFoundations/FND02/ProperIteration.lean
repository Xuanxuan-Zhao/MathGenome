import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MasterSuccessor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MasterLimit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ProperLevels

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
namespace Specs.JointFoundations.FND02.ProperIteration

variable {A : Type w} [Nonempty A] (E : A → A → Prop)
  (C : Atomic.Codes) (L : Names.Codes)

/-- The greatest prefix used for check names is the restriction of the
iteration's designated tops. The name t is unrestricted as to membership in N. -/
def strengthening :=
  ∀ K a Q S T F k θ N, MasterSuccessor.Setup E C L K a Q S T F k θ N →
    ∀ δ, E δ N → E δ a ∨ δ = a → MasterSuccessor.assertion E C L F T N δ

def preservation :=
  ∀ K U V a Q S T F, ProperLevels.presentation E C U V a Q S T F →
    ProperLevels.forcedProper E K C a Q S F → proper E K U V

def ground :=
  Decisions.result E C L ∧
  (∀ P R, isPreorder E P R → Core.Mixing.valid E C P R) ∧
  strengthening E C L ∧ preservation E C

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

def iteration_type : Prop :=
  ∃ C L, ground (A := ZFSet.{u}) Vmem C L ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      let B := inner Vmem M
      modelsZF B → satisfies B choiceAx default →
      ground B C L ∧ absolute Vmem L M ∧ MasterSuccessor.realization C L M

def local_type := Reduction.local_type.{u}
end Specs.JointFoundations.FND02.ProperIteration
