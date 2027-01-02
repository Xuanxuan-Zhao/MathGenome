import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RelativeMeager
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_03

namespace PC2D1.FND06.OrbitFusion.Expected
open EffectiveBases SmoothEnvelope FND05 SequenceTrees Lightface

def reduction : Prop :=
  ∀ {s : Set Baire} (z : Base) (E : Setoid (Point s)), IsClosed s → domain z s →
    basic z (pairs E.r) → basic z (pairs E.r)ᶜ → envelope z E ≠ E.r →
    ∃ f : Cantor → Point s, Continuous f ∧ Function.Injective f ∧
      ∀ a b, C04_03.E0.r a b ↔ E.r (f a) (f b)

end PC2D1.FND06.OrbitFusion.Expected
