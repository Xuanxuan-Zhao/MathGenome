import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.QE
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed

open FirstOrder FirstOrder.Language JointFoundations.FND03
universe w

noncomputable def JointFoundations.FND03.acf : Language.ring.Theory :=
  Theory.field ∪ FirstOrder.Field.genericMonicPolyHasRoot '' {n | 0 < n}

namespace Specs.JointFoundations.FND03

def acfQE_type : Prop := EliminatesQuantifiers_value acf

def acfModelComplete_type : Prop := ModelComplete_value.{0,0,w} acf

def acfComplete_type : Prop := ∀ p : ℕ, p.Prime ∨ p = 0 → Complete (Theory.ACF p)

end Specs.JointFoundations.FND03
