import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_01
import Mathlib.SetTheory.ZFC.Basic

open FirstOrder FirstOrder.Language JointFoundations.FND02
universe u

namespace Specs.JointFoundations.FND02

def ambientZFC_type : Prop :=
  letI := Core.interpret (fun x y : ZFSet.{u} => x ∈ y)
  ZFSet.{u} ⊨ Core.ZFC

end Specs.JointFoundations.FND02
