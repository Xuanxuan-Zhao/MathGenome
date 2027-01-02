import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.GDelta.Basic
import Mathlib.Logic.Relation

namespace PC2D1.FND06.Turbulent
universe u v

/-- Finite strings of moves in V. The initial point and each successive
landing point must belong to U, including for a string of length zero. -/
def localOrbit {G : Type u} {X : Type v} [Group G] [MulAction G X]
    (x : X) (U : Set X) (V : Set G) : Set X :=
  {y | x ∈ U ∧ Relation.ReflTransGen
    (fun a b : X => b ∈ U ∧ ∃ g ∈ V, g • a = b) x y}

/-- Turbulence of the given continuous action, FND06-D02-06. -/
def IsTurbulent (G : Type u) (X : Type v)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X] : Prop :=
  (∀ x : X, Dense (MulAction.orbit G x) ∧ IsMeagre (MulAction.orbit G x)) ∧
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∀ V : Set G, IsOpen V → 1 ∈ V → (∀ g ∈ V, g⁻¹ ∈ V) →
      (interior (closure (localOrbit x U V))).Nonempty

namespace Expected

def localOrbitType := {G : Type u} → {X : Type v} → [Group G] → [MulAction G X] →
  X → Set X → Set G → Set X

def IsTurbulentType := (G : Type u) → (X : Type v) →
  [Group G] → [TopologicalSpace G] → [IsTopologicalGroup G] → [PolishSpace G] →
  [TopologicalSpace X] → [PolishSpace X] → [Nonempty X] →
  [MulAction G X] → [ContinuousSMul G X] → Prop

end Expected
end PC2D1.FND06.Turbulent
