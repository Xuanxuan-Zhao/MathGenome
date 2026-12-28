import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.SetTopology

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Topology
namespace Specs.JointFoundations.FND07

def traceTopology_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ X T Y, isTopology E X T → incl E Y X →
    (∃! R, isSubspace E X T Y R) ∧ ∀ R, isSubspace E X T Y R → isTopology E Y R

def compactAmbient_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ X T Y R, isSubspace E X T Y R →
  (isCompact E Y R ↔ ∀ C, incl E C T → covers E Y C →
    ∃ D, incl E D C ∧ isFinite E D ∧ covers E Y D)

def compactClosed_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ X T Y R, isCompact E X T → isClosed E X T Y → isSubspace E X T Y R →
    isCompact E Y R

def compactImage_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ X T Y R f, isCompact E X T → isContinuous E X T Y R f →
    (∃ A, isRange E f A ∧ incl E A Y) ∧
    ∀ A S, isRange E f A → isSubspace E Y R A S → isCompact E A S

end Specs.JointFoundations.FND07
