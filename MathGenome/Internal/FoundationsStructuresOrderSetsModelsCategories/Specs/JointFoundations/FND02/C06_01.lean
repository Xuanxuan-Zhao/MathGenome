import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Names
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Generics
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ExternalGround

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

namespace Specs.JointFoundations.FND02

def genericThrough_type : Prop :=
  ∀ (M : ZFSet.{u}) [Countable ↥M], ∀ P R o p : ZFSet.{u},
    P ∈ M → isForcing Vmem P R o → p ∈ P →
    ∃ G, isGeneric Vmem M P R G ∧ p ∈ G

def extensionFacts (C : Core.Names.Codes) (M : ZFSet.{u}) : Prop :=
  ∀ P R o G : ZFSet.{u}, P ∈ M → R ∈ M → isForcing Vmem P R o →
    isFilter Vmem P R G → ∃ N : ZFSet.{u},
      (∀ y, y ∈ N ↔ ∃ x ∈ M, name Vmem C P x ∧ val Vmem C G x y) ∧
      transSet Vmem N ∧ M ⊆ N ∧ G ∈ N ∧
      ∀ y, isOrdSet Vmem y → (y ∈ N ↔ y ∈ M)

def forcingExtension_type : Prop :=
  ∃ (C : Core.Names.Codes) (S : Finset L.Sentence),
    laws (M := ZFSet.{u}) Vmem C ∧ (S : L.Theory) ⊆ ZF ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      (modelsZF (inner Vmem M) → extensionFacts C M) ∧
      ((∀ σ ∈ S, satisfies (inner Vmem M) σ default) → extensionFacts C M)

end Specs.JointFoundations.FND02
