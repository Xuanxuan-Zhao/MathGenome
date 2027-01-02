import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentDiagram

open JointFoundations.FND02
namespace PC2D1.FND06.DescentUltrapower
open DescentDiagram Iteration PreExtender ExtenderTruth ChangeBase
universe u

def expected : Prop :=
  ∀ (S P T X Y Z : Model.{u}) (a : Active S.S P.S T.S) (h : Hull.{u}),
    h.Lifts X.set S.set → h.Lifts Y.set P.set → h.Lifts Z.set T.set →
    ∀ (σ : X.S.X → S.S.X) (π : Y.S.X → P.S.X) (τ : Z.S.X → T.S.X),
    SetTheory.elementary X.S.r S.S.r σ →
    SetTheory.elementary Y.S.r P.S.r π →
    SetTheory.elementary Z.S.r T.S.r τ →
    (∀ x, h.Lifts (X.val x) (S.val (σ x))) →
    (∀ y, h.Lifts (Y.val y) (P.val (π y))) →
    (∀ z, h.Lifts (Z.val z) (T.val (τ z))) →
    ∀ B : Base X.S.X Y.S.X, B.r = X.S.r → B.s = Y.S.r →
    Square B a.B π σ → Fragment B →
    ∀ e : Extender (supplier B), σ e.graph = a.E.graph →
    ∀ j : Y.S.X → Z.S.X, SetTheory.elementary Y.S.r Z.S.r j →
    τ ∘ j = a.map ∘ π →
    (∀ z, ∃ (f : Fn a.B) (b : a.B.Lg), τ z = a.repr (name a.F a.rank (f,b)) ∧
      f.val ∈ Set.range π ∧ b.val ∈ Set.range σ) →
    ∃ d : Active X.S Y.S Z.S, d.B = B ∧ d.E.graph = e.graph ∧ d.map = j

end PC2D1.FND06.DescentUltrapower
