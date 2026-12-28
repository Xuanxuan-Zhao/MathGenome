import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_8

universe u v
namespace JointTopology.Homotopy.HFibrationComparison.Spec
open HCG HCG.Spec C1_5.Spec HFiberWeak.Spec HPi.Spec

/-- It suffices to compare a single pair of corresponding fibers. -/
def totalWeak : Prop :=
  ∀ {E B : Type u} {D Y : Type v}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace D] [TopologicalSpace Y]
    [Generated E] [Generated B] [Generated D] [Generated Y]
    [PathConnectedSpace B] [PathConnectedSpace Y]
    (p : C(E,B)) (q : C(D,Y)), IsSerreFibration p → IsSerreFibration q →
    ∀ (k : C(E,D)) (l : C(B,Y)), (∀ z, q (k z) = l (p z)) →
    weakEquivalence l → ∀ (e : E),
    PathConnectedSpace (Fiber p (p e)) → PathConnectedSpace (Fiber q (q (k e))) →
    ∀ r : C(Fiber p (p e), Fiber q (q (k e))),
      (∀ a, (forgetK (r a)).val = k (forgetK a).val) →
      weakEquivalence r → weakEquivalence k

end JointTopology.Homotopy.HFibrationComparison.Spec
