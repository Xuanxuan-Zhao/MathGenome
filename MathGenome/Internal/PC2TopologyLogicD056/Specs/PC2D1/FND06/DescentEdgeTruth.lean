import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalDescentDiagram

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes
universe u
namespace PC2D1.FND06.DescentEdgeTruth.Expected
open InternalIteration InternalCuts InternalDescentDiagram

def elementary : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
    ∀ o, leastInductive E o → ∀ t, OmegaTree E o t →
    (∀ i, E i o → ∃ b k r g, Active E t i b k r g) →
    ∀ D, Diagram E o t D →
    ∀ i j b k r g β B C U J γ P F W K δ Q R X N,
    E i o → Next E i j → Active E t i b k r g →
    Row E D i β B C U J → Row E D b γ P F W K → Row E D j δ Q R X N →
    ∀ (I : Machine E o) (p : Programs), I.Laws → I.represents p →
      Embedding E I P U J

end PC2D1.FND06.DescentEdgeTruth.Expected
