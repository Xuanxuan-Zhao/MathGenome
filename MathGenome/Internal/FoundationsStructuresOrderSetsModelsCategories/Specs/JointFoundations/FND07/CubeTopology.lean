import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.SetTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.BooleanData

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Topology
namespace JointFoundations.FND07.Cube
variable {M : Type w} (E : M → M → Prop)

def agrees (D x y : M) : Prop :=
  ∀ i, E i D → ∀ b, graphValue E x i b → graphValue E y i b

/-- Product neighborhoods for discrete factors fix the values on a finite set. -/
def productOpens (S X T : M) : Prop :=
  ∀ U, E U T ↔ incl E U X ∧ ∀ x, E x U →
    ∃ D, incl E D S ∧ isFinite E D ∧ ∀ y, E y X → agrees E D x y → E y U

def prescription (S Y D p : M) : Prop :=
  incl E D S ∧ isFinite E D ∧ graphOn E p D ∧
    ∀ i b, graphValue E p i b → E b Y

def cylinder (X D p V : M) : Prop :=
  ∀ y, E y V ↔ E y X ∧ agrees E D p y

def cubeData (S Y X T B : M) : Prop :=
  isMaps E S Y X ∧ productOpens E S X T ∧
  (∀ V, E V B ↔ ∃ D p, prescription E S Y D p ∧ cylinder E X D p V) ∧
  (∀ D p, prescription E S Y D p → ∃ V, E V B ∧ cylinder E X D p V) ∧
  isBasis E X T B ∧ (∀ V, E V B → isClopen E X T V) ∧ E X B ∧
  isHausdorff E X T ∧
  (voidSet E S → (∀ x, E x X ↔ x = S) ∧ (∀ U, E U T ↔ incl E U X) ∧
    ∀ V, E V B ↔ V = X)

end JointFoundations.FND07.Cube

namespace Specs.JointFoundations.FND07
open JointFoundations.FND07.Cube

def cubeTopology_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ S Y low high, JointFoundations.FND07.Core.binaryCarrier E Y low high →
      ∃ X T B, cubeData E S Y X T B

end Specs.JointFoundations.FND07
