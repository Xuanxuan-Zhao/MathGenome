import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.NoComputableModel

open FirstOrder
namespace PC2D1.FND05.C04_03
open EffectiveSyntax Enumeration Presentation

def Spec.failures : Prop :=
  NoComputableModel.Spec.exampleTheory ∧
  ∃ (L : Language.{0,0}) (S : Signature L) (B : Presentation.Model L),
    isComputable S B ∧ ¬ DecidableSet (elementary S B)

end PC2D1.FND05.C04_03
