import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Products
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.EulerPoincare

namespace JointTopology.Bundles
open SmoothManifolds FiltrationRanks MorseInequalities P202Specs.EulerPoincare
universe v

/-- Rational finiteness used in TOP06-4.6, including both Euler formulas. -/
def morseFiniteType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type v} [TopologicalSpace M]
    (S : Manifold n a M), IsClosedManifold S →
    let X := TopCat.of M
    let C := P202Specs.CupProduct.H ℚ X
    (∀ j : ℕ, FiniteDimensional ℚ (H ℚ X j) ∧ FiniteDimensional ℚ (C j) ∧
      Module.finrank ℚ (C j) = b ℚ X j ∧
      (n < j → Subsingleton (H ℚ X j) ∧ Subsingleton (C j))) ∧
    ∃ h : HomologyFiniteType ℚ M,
      topologicalEuler M h = eulerSum (b ℚ X) n ∧
      topologicalEuler M h = eulerSum (fun j => Module.finrank ℚ (C j)) n

end JointTopology.Bundles
