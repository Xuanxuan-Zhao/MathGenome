import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ThinArithmetic

namespace PC2D1.FND06.ThinTableau
open ThinArithmetic
universe u

def Expected.tableau : Prop :=
  ∀ (t : Bernstein.Test) (G : GridReader) (R : Reader),
    ∃ Q : StageReader, Stage.{u} t Q G R

end PC2D1.FND06.ThinTableau
