import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentDiagram
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ChangeBase

namespace PC2D1.FND06.DescentExtender
open DescentDiagram PreExtender ChangeBase
universe u

def expected : Prop :=
  ∀ {X Y S P : Model.{u}} {B : Base X.S.X Y.S.X} {C : Base S.S.X P.S.X},
    B.r = X.S.r → B.s = Y.S.r → C.r = S.S.r → C.s = P.S.r →
    ∀ {π : Y.S.X → P.S.X} {σ : X.S.X → S.S.X}, Square B C π σ →
    ∀ (E : Extender (supplier C)) (g : X.S.X), σ g = E.graph →
      ∃ e : Extender (supplier B), e.graph = g

end PC2D1.FND06.DescentExtender
