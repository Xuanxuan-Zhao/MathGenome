import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentHull

open JointFoundations.FND02
namespace PC2D1.FND06.B2RegularSegment
open DescentDiagram FiniteClosure
universe u

def Expected.segment : Prop :=
  ∀ S : Model.{u}, SetTheory.models S.S.r Core.ZFC → Good S.S →
  ∀ β : S.S.X, Regular S.S β →
  ∃ X : Model.{u},
    (∀ z, z ∈ X.set ↔ ∃ x, S.val x = z ∧ z.rank < (S.val β).rank) ∧
    CountablyClosed X.S ∧
    ∀ (i : X.S.X) (x : S.S.X), X.val i = S.val x →
      (PreExtender.IsOrdinal X.S.r i → LocalTheory X.S i) ∧
      (Regular S.S x → Regular X.S i) ∧
      (Iteration.Inaccessible S.S x → Iteration.Inaccessible X.S i)

end PC2D1.FND06.B2RegularSegment
