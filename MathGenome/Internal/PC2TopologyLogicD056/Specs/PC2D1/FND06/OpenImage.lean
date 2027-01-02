import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.UnitInterval

namespace PC2D1.FND06.OpenImage.Expected
open TopologicalSpace Topology Set
universe u v w

def cubeEmbedding : Prop :=
  ∀ (S : Type v) [TopologicalSpace S] [SecondCountableTopology S] [RegularSpace S] [T1Space S],
    ∃ (ι : Type v) (_ : Countable ι) (e : S → ι → unitInterval), IsEmbedding e

def imageGdelta : Prop :=
  ∀ {P : Type u} {S : Type v} {K : Type w} [TopologicalSpace P] [PolishSpace P]
    [TopologicalSpace S] [TopologicalSpace K] [PolishSpace K]
    (p : P → S), Continuous p → IsOpenMap p → Function.Surjective p →
    ∀ (e : S → K), IsEmbedding e → IsGδ (range e)

def polishOpenImage : Prop :=
  ∀ {P : Type u} {S : Type v} [TopologicalSpace P] [PolishSpace P]
    [TopologicalSpace S] [SecondCountableTopology S] [RegularSpace S] [T1Space S]
    (p : P → S), Continuous p → IsOpenMap p → Function.Surjective p → PolishSpace S

end PC2D1.FND06.OpenImage.Expected
