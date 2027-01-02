import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelLevels
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

namespace PC2D1.FND06.C01_07
open Ordinal TopologicalSpace Filter Set
open scoped Topology
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def First (f : X → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → ∃ K : ℕ → Set X, (∀ n, IsClosed (K n)) ∧
    (⋃ n, K n) = f ⁻¹' U

def Baire (ξ : Ordinal.{0}) (f : X → Y) : Prop :=
  (ξ = 1 ∧ First f) ∨
  (1 < ξ ∧ ξ < ω₁ ∧ ∃ g : ℕ → X → Y,
    (∀ n, ∃ η, 1 ≤ η ∧ ∃ _ : η < ξ, Baire η (g n)) ∧
    ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
termination_by ξ

def Test (ξ : Ordinal.{0}) (f : X → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → BorelLevels.Additive (ξ + 1) (f ⁻¹' U)

noncomputable def endpoint (a b : ℝ) (x : Icc a b) : Fin 2 :=
  if x.val = a then 1 else 0

namespace Expected
def characterization : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] [SeparableSpace Y]
    {ξ : Ordinal.{0}}, 1 ≤ ξ → ξ < ω₁ → ∀ f : X → Y, Baire ξ f ↔ Test ξ f

def constant : Prop :=
  ∀ (s : Set ℝ), OrdConnected s → ∀ g : s → Fin 2, Continuous g → ∀ x y, g x = g y

def exampleOnInterval : Prop :=
  ∀ a b : ℝ, a < b → Baire 1 (endpoint a b) ∧
    ¬ ∃ g : ℕ → Icc a b → Fin 2, (∀ n, Continuous (g n)) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (endpoint a b x))
end Expected
end PC2D1.FND06.C01_07
