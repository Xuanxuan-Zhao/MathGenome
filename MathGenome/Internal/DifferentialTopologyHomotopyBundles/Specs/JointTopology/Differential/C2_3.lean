import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDegreeFiber
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSard
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Degree.RegularFibers

noncomputable section
namespace JointTopology.SignedDegree
open SmoothManifolds ModelData OrientationData DegreeData GlobalIntegrationData
open P202Specs.LocalOrientation P202Specs.CompactOrientation P202Specs.SingularChains
open JointTopology.OrientationSpec
variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Aligned {S : JointTopology.Manifold n .euclidean X} (r : DetData.SmoothOrientation S)
    (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth S)) : Prop :=
  ∃ s : SignedCharts S, RepresentsSignedCharts r.val s ∧ Matches ℤ s o.val

def Homological {A : P202Specs.LocalOrientation.Manifold n X}
    {B : P202Specs.LocalOrientation.Manifold n Y}
    (o : P202Specs.LocalOrientation.Orientation ℤ A)
    (p : P202Specs.LocalOrientation.Orientation ℤ B) (f : C(X,Y)) (d : ℤ) : Prop :=
  ∀ (a : homology ℤ ℤ (TopCat.of X) n) (b : homology ℤ ℤ (TopCat.of Y) n),
    HasLocalValues ℤ o.val Set.univ (absoluteToSupported ℤ X n a) →
    HasLocalValues ℤ p.val Set.univ (absoluteToSupported ℤ Y n b) →
    Degree ℤ n f a b d

def comparisonType : Prop :=
  ∀ (n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (S : JointTopology.Manifold n .euclidean X) (T : JointTopology.Manifold n .euclidean Y)
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace Y]
    (r : DetData.SmoothOrientation S) (t : DetData.SmoothOrientation T) (f : C(X,Y)),
    (∃ o, Aligned r o) ∧ (∃ p, Aligned t p) ∧
    ∀ o p, Aligned r o → Aligned t p →
    (∃! d, Homological o p f d) ∧
    ∀ d, Homological o p f d →
      (¬ Function.Surjective f → d = 0) ∧
      (IsSmooth S T f → FiberFormula f r t d ∧
        (ConnectedSpace X → ∃ I J, IsIntegral r I ∧ IsIntegral t J ∧ HasDegree S T f r t I J d))
end JointTopology.SignedDegree
