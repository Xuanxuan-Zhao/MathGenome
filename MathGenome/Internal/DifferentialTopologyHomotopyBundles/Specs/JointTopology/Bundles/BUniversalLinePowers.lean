import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveProducts

namespace JointTopology.Bundles.UniversalLinePowers
open P202Specs.CupProduct

def realType : Prop :=
  ∀ μ : NaturalCohomologyRing.{0,0} (ZMod 2),
    ∃ W : VBundle ℝ (LineSpaces.Infinite ℝ), LineClass.Taut W ∧ W.rank = 1 ∧
      ProjectiveProducts.Products (K := ℝ) μ (Characteristic.sw μ W 1)

def complexType : Prop :=
  ∀ μ : NaturalCohomologyRing.{0,0} ℤ,
    ∃ W : VBundle ℂ (LineSpaces.Infinite ℂ), LineClass.Taut W ∧ W.rank = 1 ∧
      ProjectiveProducts.Products (K := ℂ) μ (Characteristic.chern μ W 1)

end JointTopology.Bundles.UniversalLinePowers
