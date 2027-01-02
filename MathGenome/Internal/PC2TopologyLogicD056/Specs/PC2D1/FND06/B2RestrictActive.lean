import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentHull

open JointFoundations.FND02
namespace PC2D1.FND06.B2RestrictActive
open Iteration FiniteClosure DescentDiagram
universe u

def Expected : Prop :=
  ∀ (S P T : Model.{u}), Good S.S → Good P.S → Good T.S →
    SetTheory.models S.S.r Core.ZFC → SetTheory.models P.S.r Core.ZFC →
    SetTheory.models T.S.r Core.ZFC →
    ∀ (A : Active S.S P.S T.S), A.Nice →
    ∀ (α : S.S.X) (β : P.S.X), Regular S.S α → Regular P.S β →
    Regular T.S (A.map β) → P.S.r A.B.cut β →
    (∃ s, Core.isSuccessorCardinal S.S.r A.B.support s ∧ S.S.r s α ∧
      (S.val A.E.graph).rank < (S.val α).rank) →
    ∀ (X Y Z : Model.{u}),
    (∀ z, z ∈ X.set ↔ ∃ x, S.val x = z ∧ z.rank < (S.val α).rank) →
    (∀ z, z ∈ Y.set ↔ ∃ x, P.val x = z ∧ z.rank < (P.val β).rank) →
    (∀ z, z ∈ Z.set ↔ ∃ x, T.val x = z ∧ z.rank < (T.val (A.map β)).rank) →
    CountablyClosed X.S → CountablyClosed Y.S → CountablyClosed Z.S →
    (∀ i, PreExtender.IsOrdinal X.S.r i → LocalTheory X.S i) →
    (∀ i, PreExtender.IsOrdinal Y.S.r i → LocalTheory Y.S i) →
    (∀ i, PreExtender.IsOrdinal Z.S.r i → LocalTheory Z.S i) →
    ∃ b : Active X.S Y.S Z.S, X.val b.E.graph = S.val A.E.graph ∧
      X.val b.B.κ = S.val A.B.κ ∧ X.val b.B.support = S.val A.B.support ∧
      Y.val b.B.cut = P.val A.B.cut ∧
      ∀ i x, Y.val i = P.val x → Z.val (b.map i) = T.val (A.map x)

end PC2D1.FND06.B2RestrictActive
