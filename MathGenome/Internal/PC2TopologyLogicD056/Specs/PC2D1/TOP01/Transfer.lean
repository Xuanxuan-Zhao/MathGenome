import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Families

universe u v
namespace PC2D1.TOP01.Expected

def closure_transfer : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y] [T2Space Y]
    (F : Set C(X, Y)), IsKSpace X → EqOnCompacts (J '' F) →
    (∀ g ∈ productClosure F, Continuous g) ∧
    J '' compactOpenClosure F = productClosure F ∧
    (∃ e : compactOpenClosure F ≃ₜ productClosure F, ∀ f, (e f).val = J f.val) ∧
    J '' pointwiseClosure F = productClosure F

end PC2D1.TOP01.Expected
