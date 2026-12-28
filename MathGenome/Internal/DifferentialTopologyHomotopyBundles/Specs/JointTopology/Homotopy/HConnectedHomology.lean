import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_4

open CategoryTheory HomologicalComplex P202Specs.SingularChains
open P202Specs.UniversalCoefficientsHomology P202Specs.CohomologyPairs
open P202Specs.Topology
universe u v
namespace JointTopology.Homotopy.HConnectedHomology.Spec
open HPi.Spec

def comparison : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [HCG.Spec.Generated X] [HCG.Spec.Generated Y] (f : C(X,Y)) (n : ℕ), 2 ≤ n →
    Nonempty X → (∀ a b : X, Joined a b) → (∀ a b : Y, Joined a b) →
    (∀ x : X, Subsingleton (positivePi 0 X x)) →
    (∀ y : Y, Subsingleton (positivePi 0 Y y)) →
    (∀ r : ℕ, n < r+1 → ∀ y : Y, Subsingleton (positivePi r Y y)) →
    (∀ r : ℕ, r+1 ≤ n → ∀ x : X,
      Function.Bijective (higherInduced r (⟨f, rfl⟩ : PointedMap X Y x (f x)))) →
    let F := chainMap ℤ ℤ (TopCat.ofHom f)
    ∀ (A : Type v) [AddCommGroup A] (i : ℕ), i ≤ n →
      IsIso (homologyMap (((tensorFunctor ℤ A).mapHomologicalComplex _).map F) i) ∧
      IsIso (homologyMap ((dualComplexFunctor ℤ A (.down ℕ)).map F.op) i)

end JointTopology.Homotopy.HConnectedHomology.Spec
