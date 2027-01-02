import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CopyCut
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FiniteClosure

namespace PC2D1.FND06.CopyMissingElementary
open Iteration FiniteClosure
universe u

def expected : Prop :=
  ∀ {M Q U N P V : Stage.{u}} (A : Active M Q U) (B : Active N P V),
    LocalTheory M A.B.support → LocalTheory N B.B.support →
    ∀ σ : M.X → N.X, SetTheory.elementary M.r N.r σ →
    σ A.B.κ = B.B.κ → σ A.B.support = B.B.support → σ A.E.graph = B.E.graph →
    ((Missing A.E.toShort A.B.support ∧ ∀ d, M.r d A.B.support → ¬ Missing A.E.toShort d) ↔
     (Missing B.E.toShort B.B.support ∧ ∀ d, N.r d B.B.support → ¬ Missing B.E.toShort d))

end PC2D1.FND06.CopyMissingElementary
