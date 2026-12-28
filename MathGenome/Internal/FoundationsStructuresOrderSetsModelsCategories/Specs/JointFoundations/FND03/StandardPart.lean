import Mathlib.Algebra.Ring.Subring.Basic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D04_01
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Ideal.Defs

noncomputable section
open Filter
universe u
namespace JointFoundations.FND03.StandardPart
variable {I : Type u} (U : Ultrafilter I)

abbrev Hyper := Germ U.toFilter ℝ

def diag : ℝ →+* Hyper U where
  toFun := Germ.const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def Bounded (x : Hyper U) : Prop := ∃ r : ℝ, 0 < r ∧ |x| ≤ diag U r

def Tiny (x : Hyper U) : Prop := ∀ ε : ℝ, 0 < ε → |x| < diag U ε

/-- Used on standard-bounded elements only. -/
def st (x : Hyper U) : ℝ := sSup {r : ℝ | diag U r ≤ x}

end JointFoundations.FND03.StandardPart

open JointFoundations.FND03.StandardPart
namespace Specs.JointFoundations.FND03.StandardPart

def standardPart : Prop :=
  ∀ {I : Type u} (U : Ultrafilter I),
    (∀ r, diag U r = JointFoundations.FND03.Sorted.diagonal U r) ∧
    (∃ F : Subring (Hyper U), (∀ x, x ∈ F ↔ Bounded U x) ∧
      (∀ r, diag U r ∈ F) ∧
      ∃ J : Ideal F, (∀ x : F, x ∈ J ↔ Tiny U x.val) ∧
        ∀ x y z : F, x ∈ J → z ∈ J → x ≤ y → y ≤ z → y ∈ J) ∧
    (∀ x, Tiny U x → Bounded U x) ∧
    (∀ x, Bounded U x → ∀ r, Tiny U (x - diag U r) ↔ st U x = r) ∧
    (∀ r, st U (diag U r) = r)

end Specs.JointFoundations.FND03.StandardPart
