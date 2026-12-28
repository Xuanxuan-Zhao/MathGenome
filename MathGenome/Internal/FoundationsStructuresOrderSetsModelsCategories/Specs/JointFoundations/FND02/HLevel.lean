import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Sizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClosureFormula

namespace JointFoundations.FND02.Core

variable {α : Type}

/-- Membership in Hθ. Bind the singleton of x, its transitive closure,
and finally a cardinal in θ measuring that closure. -/
def memHLevel (x θ : α) : Form α :=
  exist (unordered (some x) (some x) none ⊓
    exist (TC (some none) none ⊓
      bex (some (some θ)) (cardinalOf (some none) none)))

/-- The graph h = Hθ in the membership language. -/
def hLevel (θ h : α) : Form α :=
  univ ((mem none (some h)).iff (memHLevel none (some θ)))

end JointFoundations.FND02.Core

open JointFoundations.FND02
namespace Specs.JointFoundations.FND02

def memHLevel_type := ∀ {α : Type}, α → α → Form α
def hLevel_type := ∀ {α : Type}, α → α → Form α

end Specs.JointFoundations.FND02
