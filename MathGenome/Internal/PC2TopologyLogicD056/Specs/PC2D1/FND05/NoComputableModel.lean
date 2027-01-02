import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CertificateSearch
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Presentation

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.NoComputableModel
open EffectiveSyntax Enumeration Presentation CertificateSearch

def Spec.exampleTheory : Prop :=
  ∃ (L : Language.{0,0}) (S : Signature L) (T : L.Theory),
    CE (sent S '' T) ∧ CE (consequences S T) ∧
    (∃ I : L.Structure Unit, letI := I; Unit ⊨ T) ∧
    ∀ B : Presentation.Model L, isComputable S B →
      (letI := B.interp; ¬ B.domain ⊨ T)

end PC2D1.FND05.NoComputableModel
