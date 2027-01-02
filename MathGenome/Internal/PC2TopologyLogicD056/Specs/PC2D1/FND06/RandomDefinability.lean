import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelAlgebra

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic PC2D1.FND06.GroundCodes
namespace PC2D1.FND06.BorelForcing.Expected

def randomDefinability : Prop :=
  ∀ {W : Set ZFSet.{u}} {o a : W} {B : Data W}, ground W →
    leastInductive (rel W) o → Two (rel W) a → Presentation (rel W) o a .null B →
    ∀ G x, generic W B.P.val B.R.val G → finiteSeq Vmem a.val o.val x →
      Reads W o a B G x → ∀ U : Set ZFSet.{u}, SetTheory.transitiveModel Vmem U Core.ZF →
        W ⊆ U → x ∈ U → G ∈ U

end PC2D1.FND06.BorelForcing.Expected
