import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentDiagram

namespace PC2D1.FND06.DescentBase
open Iteration FiniteClosure DescentDiagram PreExtender
universe u

def expected : Prop :=
  ∀ (S P T X Y : Model.{u}) (a : Active S.S P.S T.S),
    Good S.S → LocalTheory S.S a.B.support → LocalTheory P.S a.B.cut →
    ∀ h : Hull.{u}, h.Lifts X.set S.set → h.Lifts Y.set P.set →
    ∀ (σ : X.S.X → S.S.X) (π : Y.S.X → P.S.X),
    SetTheory.elementary X.S.r S.S.r σ → SetTheory.elementary Y.S.r P.S.r π →
    (∀ x, h.Lifts (X.val x) (S.val (σ x))) →
    (∀ y, h.Lifts (Y.val y) (P.val (π y))) →
    ∀ (k r : X.S.X) (c : Y.S.X), σ k = a.B.κ → σ r = a.B.support → π c = a.B.cut →
    ∃ B : Base X.S.X Y.S.X, B.r = X.S.r ∧ B.s = Y.S.r ∧
      B.κ = k ∧ B.support = r ∧ B.cut = c ∧ ChangeBase.Square B a.B π σ ∧
      ExtenderTruth.Fragment B

end PC2D1.FND06.DescentBase
