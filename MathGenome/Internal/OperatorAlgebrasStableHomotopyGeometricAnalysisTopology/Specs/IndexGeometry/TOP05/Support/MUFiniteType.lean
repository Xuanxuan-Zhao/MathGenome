import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RankOne
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.AdamsCompletion

open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.MUFiniteTypeSpec
open ThomLevels

def input : Prop :=
  ∀ (T : Utower) (B : ThomRingSpec.Ring T), T.finiteReduction → T.blocks →
    ThomRingSpec.comparison B → ThomRingSpec.swapHomotopy B →
    ∀ d, RankOneSpec.Stage T B d → ∀ Y, interleaves T.level d Y →
      ∀ P : TheoriesSpec.Presentation.{0},
        let X := (TowerSpec.seq P).obj Y
        AdamsCompletionSpec.Input P X ∧
        (∀ j : ℤ, j < 0 → Subsingleton (AdamsSpec.group X j)) ∧
        Nonempty (AdamsSpec.group X 0 ≃+ ℤ)

end IndexGeometry.TOP05.MUFiniteTypeSpec
