import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Absorption

open PC2D1.FND06.CollapseOrder PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open PC2D1.FND06.Absorption
universe u
namespace PC2D1.FND06.AbsorptionTransport.Expected

def transport : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W] (κ δ : ZFSet.{u})
      (l P R o I J t : W), context W κ → δ ∈ κ → l.val ∈ above κ δ →
      forcing W P.val R.val o.val → forcing W I.val J.val t.val →
      tree W l P R → tree W l I J → ∀ V,
      followed W P.val R.val (tail κ δ) (order (tail κ δ)) V ↔
      followed W I.val J.val (tail κ δ) (order (tail κ δ)) V

end PC2D1.FND06.AbsorptionTransport.Expected
