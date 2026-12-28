import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObCo
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HDiskClass

noncomputable section
universe u v w
namespace JointTopology.Homotopy.HObFiberClass.Spec
open P202.Cellular P202Specs.Topology SubgroupCover HCG.Spec HTransport.Spec C1_5.Spec
open HObCo.Spec HDiskClass.Spec

def comparison : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (f : C(X,B)) (p : C(E,B)), IsHurewiczFibration.{u,v,u} p →
    ∀ r : ℕ, (∀ y, ConnectedThrough (HTransport.Spec.Fiber p y) (r+2)) →
    ∀ (L : System f p r) (b : X) (a : HTransport.Spec.Fiber p (f b)),
    ∃ (R : Family.{u}) (F : Absolute.{u}), specializes R F ∧ sphereFormula F ∧
      ∀ (x : X) (g : PathClass b x), let Y := HTransport.Spec.Fiber p (f x)
        ∃ J : M r a →+ (H (r+2)).obj (TopCat.of Y), Function.Injective J ∧
          ∀ (y : Y) (v : M r a), J v = F r Y y (L.T g a y v).toMul

end JointTopology.Homotopy.HObFiberClass.Spec
