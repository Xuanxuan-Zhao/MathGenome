import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Absorption

open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.CollapseOrder PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open PC2D1.FND06.Absorption
universe u
namespace PC2D1.FND06.AbsorptionTree.Expected

def result : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W] (κ : ZFSet.{u})
    (l P R o : W), context W κ → l.val ∈ indices κ → regularUncountable (rel W) l →
    forcing W P.val R.val o.val → SmallForcing.Small (rel W) l P → tree W l P R

end PC2D1.FND06.AbsorptionTree.Expected
