import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Chains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCG
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFreeCone

open CategoryTheory HomologicalComplex P202Specs.SingularChains
open P202Specs.UniversalCoefficientsHomology P202Specs.CohomologyPairs
universe u v
namespace JointTopology.Homotopy.C2_4.Spec

/-- Ordinary singular chains in nonnegative degrees. Constant coefficients
use tensor product for chains and unrestricted linear dual for cochains. -/
def weakHomology : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [HCG.Spec.Generated X] [HCG.Spec.Generated Y] (f : C(X,Y)),
    HPi.Spec.weakEquivalence f →
    let F := chainMap ℤ ℤ (TopCat.ofHom f)
    homotopyEquivalences _ _ F ∧
    ∀ (A : Type v) [AddCommGroup A] (n : ℕ),
      IsIso (homologyMap (((tensorFunctor ℤ A).mapHomologicalComplex _).map F) n) ∧
      IsIso (homologyMap ((dualComplexFunctor ℤ A (.down ℕ)).map F.op) n)

end JointTopology.Homotopy.C2_4.Spec
