import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_08
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_07
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_04
import Mathlib.SetTheory.Cardinal.Ordinal

namespace PC2D1.FND06.C03_06
open FND05.SequenceTrees GameRules Cardinal
universe u

def Thin {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ¬ ∃ f : Cantor → X, Topology.IsEmbedding f ∧ Set.range f ⊆ A

namespace Expected
def bound : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X),
    Analytic.coanalytic A → Thin A → #A ≤ ℵ₁

def countable : Prop :=
  (∀ B : Set Baire, Analytic.analytic B → Determined (C06_01.full B)) →
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X),
    Analytic.coanalytic A → Thin A → A.Countable

open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible Bernstein ThinGraph

/-- In the full presentation of the model, the graph is defined by a
universal real quantifier over the arithmetic test p with parameter k. -/
def constructible : Prop :=
  ∃ (P : Programs) (p : Bernstein.Test),
  ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), modelsZF F →
    ∀ w, leastInductive F w → ∀ z, voidSet F z →
    (∃ B : Machine F w, B.Laws ∧ B.represents P ∧ B.codeSets) ∧
    (relativeL F P z = {x | Core.satisfies F (Core.Constructible.inL P ()) (fun _ => x)}) ∧
    (Core.satisfies F (Core.Constructible.vEqualsL P) default →
      ∃ (S : Set N) (_ : ∀ x, x ∈ S) (v : S), v.val = w ∧
        let E := sub F S
        ∃ k G C, setIncl E k v ∧ graphOn E G C ∧
          (∀ x y, graphValue E G x y → Point E v x y) ∧
          (∀ x d f g a y, setIncl E x v → Bernstein.Binary E v d →
            Bernstein.Binary E v f → Bernstein.Binary E v g → Bernstein.Binary E v a →
            Pack E d f g a y → (graphValue E G x y ↔ Matrix E v p k x d f g a)) ∧
          ¬ injectsInto E G v ∧ ThinProduct E v G)
end Expected
end PC2D1.FND06.C03_06
