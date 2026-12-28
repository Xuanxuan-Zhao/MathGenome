import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HReplacements
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_5

noncomputable section
universe u
namespace JointTopology.Homotopy.HPathFib.Spec
open HCG HCG.Spec HReplacements.Spec C1_5.Spec
open scoped unitInterval

def endpointType : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [Generated X] [Generated Y] (f : C(X,Y)),
    ∃ hg : Generated (mappingPath f), ∃ hc : Continuous (pathProj f),
      letI := hg
      IsHurewiczFibration.{u,u,u} ⟨pathProj f, hc⟩

def shrinkType : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [Generated X] [Generated Y] (f : C(X,Y)),
    Continuous (constantPath f) ∧ Continuous (pathSource f) ∧
    (∀ x, pathSource f (constantPath f x) = x) ∧
    ∃ H : C(kProd (mappingPath f) I, mappingPath f),
      (∀ z, H (forgetK.symm (z,0)) = constantPath f (pathSource f z)) ∧
      (∀ z, H (forgetK.symm (z,1)) = z) ∧
      (∀ x t, H (forgetK.symm (constantPath f x,t)) = constantPath f x) ∧
      ∀ z t, pathSource f (H (forgetK.symm (z,t))) = pathSource f z ∧
        ∀ s, forgetK (forgetK (H (forgetK.symm (z,t)))).val.2 s =
          forgetK (forgetK z).val.2 (t*s)

def pullbackType : Prop :=
  ∀ {E B X : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
    [Generated E] [Generated B] [Generated X] (p : C(E,B)) (g : C(X,B)),
    ∃ hg : Generated (kPullback p g),
      letI := hg
      ∃ q : C(kPullback p g, X), (∀ z, q z = (forgetK z).val.2) ∧
        (IsHurewiczFibration.{u,u,u} p → IsHurewiczFibration.{u,u,u} q) ∧
        (IsSerreFibration p → IsSerreFibration q)

end JointTopology.Homotopy.HPathFib.Spec
