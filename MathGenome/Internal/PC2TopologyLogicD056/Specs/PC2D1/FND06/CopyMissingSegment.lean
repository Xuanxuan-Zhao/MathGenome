import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CopyCut
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FiniteClosure

open JointFoundations.FND02
namespace PC2D1.FND06.CopyMissingSegment
open Iteration FiniteClosure ExtenderTruth ChangeBase
universe u

def restrictExpected : Prop :=
  ∀ {M Q U N P V : Stage.{u}} (A : Active M Q U) (B : Active N P V),
    A.Nice → SetTheory.models M.r Core.ZFC → Good M → Good N →
    LocalTheory N B.B.support → Fragment (supplier B.B) →
    ∀ (c : M.X → ZFSet.{u}) (d : N.X → ZFSet.{u}),
    Mostowski.Images M.r c → Mostowski.Images N.r d →
    Function.Injective c → Function.Injective d →
    ∀ β, Core.isInitial M.r β → ∀ s, Core.isSuccessorCardinal M.r A.B.support s →
    M.r s β →
    (∀ z, (∃ x, d x = z) ↔ ∃ y, c y = z ∧ z.rank < (c β).rank) →
    d B.B.κ = c A.B.κ → d B.B.support = c A.B.support → d B.E.graph = c A.E.graph →
    Missing B.E.toShort B.B.support ∧ ∀ b, N.r b B.B.support → ¬ Missing B.E.toShort b

end PC2D1.FND06.CopyMissingSegment
