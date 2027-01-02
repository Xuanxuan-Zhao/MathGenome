import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelForcing
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_13
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Constructible

universe u
namespace PC2D1.FND06.BorelWitness
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open ForceAtomic ForceData GroundCodes BorelForcing

/-- A common section table t may be any real of the inner ground, in
particular a table recursive in its parameter. The inclusion is evaluated
on all ambient binary sequences. -/
def Expected.witness : Prop :=
  ∀ W : Set ZFSet.{u}, ground W → (∀ a, isOrdSet Vmem a → a ∈ W) →
  ∀ o two t : W, leastInductive (rel W) o → Two (rel W) two → incl (rel W) t o →
  ∀ I x, Avoids I W o two x → D01_13.Holds Vmem o.val t.val x →
    ∃ c : Code W, Valid (rel W) o c ∧ Holds Vmem o.val (liftCode c) x ∧
      ∀ z, finiteSeq Vmem two.val o.val z → Holds Vmem o.val (liftCode c) z →
        D01_13.Holds Vmem o.val t.val z

end PC2D1.FND06.BorelWitness
