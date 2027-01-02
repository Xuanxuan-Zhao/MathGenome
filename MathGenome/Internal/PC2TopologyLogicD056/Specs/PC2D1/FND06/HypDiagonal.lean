import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_05

namespace PC2D1.FND06.HypDiagonal.Expected
open FND05 Lightface

def nonanalytic : Prop :=
  ¬ Sigma11 (m := 0) (r := 1) none (fun _ x => x 0 ∈ C05_05.HYP none)

end PC2D1.FND06.HypDiagonal.Expected
