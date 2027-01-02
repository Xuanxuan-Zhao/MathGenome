import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelForcing

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic PC2D1.FND06.GroundCodes
namespace PC2D1.FND06.BorelForcing.Expected

def randomAvoidance : Prop :=
  ∀ {W : Set ZFSet.{u}} {o a : W} {B : Data W}, ground W →
    leastInductive (rel W) o → Two (rel W) a → Presentation (rel W) o a .null B →
    ∀ x, Avoids .null W o a x → ∃ G, generic W B.P.val B.R.val G ∧ Reads W o a B G x

end PC2D1.FND06.BorelForcing.Expected
