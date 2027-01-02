import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OBCore

namespace PC2D1.FND05.OracleBlocks.CompilerSpec

def block : Prop := ∀ {f : Family}, Generated f → Block f
def uniform : Prop := ∀ {f : Family}, Generated f → Uniform f

end PC2D1.FND05.OracleBlocks.CompilerSpec
