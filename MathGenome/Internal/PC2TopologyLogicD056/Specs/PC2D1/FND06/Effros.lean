import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C01_02
import Mathlib.Topology.Sets.Closeds

namespace PC2D1.FND06.Effros
open TopologicalSpace
universe u

def hit {X : Type u} [TopologicalSpace X] (U : Set X) : Set (Closeds X) :=
  {F | ∃ x ∈ F, x ∈ U}

instance effrosSpace {X : Type u} [TopologicalSpace X] : MeasurableSpace (Closeds X) :=
  MeasurableSpace.generateFrom {s | ∃ U : Set X, IsOpen U ∧ hit U = s}

namespace Expected
def hitType := {X : Type u} → [TopologicalSpace X] → Set X → Set (Closeds X)
def spaceType := {X : Type u} → [TopologicalSpace X] → MeasurableSpace (Closeds X)

def standard : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X], StandardBorelSpace (Closeds X)

def measurable_hit : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {U : Set X}, IsOpen U → MeasurableSet (hit U)
end Expected
end PC2D1.FND06.Effros
