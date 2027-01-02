import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Capacity
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Ellentuck

namespace PC2D1.FND06.C03_08.Expected
open Ellentuck
universe u

def analytic_capacitable : Prop := Capacity.Expected.analytic_capacitable.{u}

def analytic_ramsey : Prop :=
  ∀ [p : @PolishSpace X ordinary] (E : Set X),
    @Analytic.analytic X ordinary p E → CompletelyRamsey E

end PC2D1.FND06.C03_08.Expected
