import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSyntax
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSyntaxSubst
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSyntaxWitness
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSyntaxTransport
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntaxCore
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntaxParsing

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntaxSubst
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntaxTransport
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSyntaxWitness
namespace PC2D1.FND05.RMSyntax

theorem closures_conditional : Expected.closures := Core.closures

theorem folds_conditional : Expected.folds := Core.folds

theorem parsing_conditional : Expected.parsing := Parsing.parsing

theorem substitution_conditional (h : Subst.Expected.substitution) :
    Expected.substitution := h

theorem chains_conditional : Expected.chains := Core.chains

theorem logic_conditional : Expected.logic := Core.logic

theorem replacement_conditional : Expected.replacement := Core.replacement

theorem witnesses_conditional (h : Witness.Expected.witnesses) :
    Expected.witnesses := h

theorem transport_conditional (h : Transport.Expected.transport) :
    Expected.transport := h

end PC2D1.FND05.RMSyntax

theorem _root_.«PC2D1».«FND05».«RMSyntax».«chains» : _root_.«PC2D1».«FND05».«RMSyntax».«Expected».«chains» :=
  @_root_.«PC2D1».«FND05».«RMSyntax».«chains_conditional»
theorem _root_.«PC2D1».«FND05».«RMSyntax».«closures» : _root_.«PC2D1».«FND05».«RMSyntax».«Expected».«closures» :=
  @_root_.«PC2D1».«FND05».«RMSyntax».«closures_conditional»
theorem _root_.«PC2D1».«FND05».«RMSyntax».«folds» : _root_.«PC2D1».«FND05».«RMSyntax».«Expected».«folds» :=
  @_root_.«PC2D1».«FND05».«RMSyntax».«folds_conditional»
theorem _root_.«PC2D1».«FND05».«RMSyntax».«logic» : _root_.«PC2D1».«FND05».«RMSyntax».«Expected».«logic» :=
  @_root_.«PC2D1».«FND05».«RMSyntax».«logic_conditional»
theorem _root_.«PC2D1».«FND05».«RMSyntax».«parsing» : _root_.«PC2D1».«FND05».«RMSyntax».«Expected».«parsing» :=
  @_root_.«PC2D1».«FND05».«RMSyntax».«parsing_conditional»
theorem _root_.«PC2D1».«FND05».«RMSyntax».«replacement» : _root_.«PC2D1».«FND05».«RMSyntax».«Expected».«replacement» :=
  @_root_.«PC2D1».«FND05».«RMSyntax».«replacement_conditional»
theorem _root_.«PC2D1».«FND05».«RMSyntax».«substitution» : _root_.«PC2D1».«FND05».«RMSyntax».«Expected».«substitution» :=
  @_root_.«PC2D1».«FND05».«RMSyntax».«substitution_conditional» (@_root_.«PC2D1».«FND05».«RMSyntax».«Subst».«substitution»)
theorem _root_.«PC2D1».«FND05».«RMSyntax».«transport» : _root_.«PC2D1».«FND05».«RMSyntax».«Expected».«transport» :=
  @_root_.«PC2D1».«FND05».«RMSyntax».«transport_conditional» (@_root_.«PC2D1».«FND05».«RMSyntax».«Transport».«transport»)
theorem _root_.«PC2D1».«FND05».«RMSyntax».«witnesses» : _root_.«PC2D1».«FND05».«RMSyntax».«Expected».«witnesses» :=
  @_root_.«PC2D1».«FND05».«RMSyntax».«witnesses_conditional» (@_root_.«PC2D1».«FND05».«RMSyntax».«Witness».«witnesses»)
