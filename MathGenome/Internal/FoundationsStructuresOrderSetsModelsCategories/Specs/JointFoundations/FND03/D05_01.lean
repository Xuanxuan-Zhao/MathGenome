import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.StandardPart
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Order.Hom.Ring

open JointFoundations.FND03.StandardPart
universe u
namespace Specs.JointFoundations.FND03.D05_01

def quotientTheorem : Prop :=
  ∀ {I : Type u} (U : Ultrafilter I),
    ∃ F : Subring (Hyper U), (∀ x, x ∈ F ↔ Bounded U x) ∧
      (∀ r, diag U r ∈ F) ∧
      ∃ J : Ideal F, (∀ x : F, x ∈ J ↔ Tiny U x.val) ∧
        (∀ x y z : F, x ∈ J → z ∈ J → x ≤ y → y ≤ z → y ∈ J) ∧
        J.IsMaximal ∧ IsField (F ⧸ J) ∧
        (∀ x : F, ∃! r : ℝ, Tiny U (x.val - diag U r)) ∧
        ∃ f : F →+* ℝ, (∀ x, f x = st U x.val) ∧ Function.Surjective f ∧
          RingHom.ker f = J ∧
          ∃ _ : LinearOrder (F ⧸ J), IsStrictOrderedRing (F ⧸ J) ∧
            ∃ e : (F ⧸ J) ≃+*o ℝ, (∀ x, e (Ideal.Quotient.mk J x) = f x) ∧
              ∀ x y : F, Ideal.Quotient.mk J x ≠ Ideal.Quotient.mk J y →
                (Ideal.Quotient.mk J x < Ideal.Quotient.mk J y ↔ x < y)

end Specs.JointFoundations.FND03.D05_01
