import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DArclength
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.Ring.Periodic

namespace JointTopology.One
open Arc SmoothManifolds ModelData Filter Topology
noncomputable section
universe u
variable {M : Type u} [TopologicalSpace M] {a : ModelKind}

/-- Two-sided smooth coordinate test for a homeomorphism from the line or
the quotient circle. The parameter is the identity or the standard projection
from ℝ. At every lift the chart expression has a smooth local inverse, which
also gives a local lift of the inverse homeomorphism. -/
def SmoothCoordinates (S : Manifold 1 a M) (c : ℝ → M) : Prop :=
  ∀ t, ∃ d ∈ S.smoothStructure.val, c t ∈ d.source ∧
    let w := fun s => (d (c s)).val 0
    ContDiffAt ℝ (⊤ : ℕ∞) w t ∧
    ∃ g : ℝ → ℝ, ContDiffAt ℝ (⊤ : ℕ∞) g (w t) ∧
      (∀ᶠ s in 𝓝 t, g (w s) = s) ∧
      (∀ᶠ p in 𝓝 (c t), p ∈ d.source ∧ c (g ((d p).val 0)) = p)

def Models (S : Manifold 1 a M) (c : ℝ → M) : Prop :=
  SmoothCoordinates S c ∧
  ((∃ h : ℝ ≃ₜ M, ⇑h = c) ∨
   ∃ P : ℝ, 0 < P ∧ ∃ h : AddCircle P ≃ₜ M, ∀ t : ℝ, h t = c t)

def trajectoryType : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold 1 a M), IsBoundaryless S →
    ∀ (f : M → Euclidean 3) (A : Atlas M), (∀ p, ∃ e ∈ A, p ∈ e.target) →
    (∀ e ∈ A, Chart S f e ∧ ∀ t ∈ e.source, Straight A e t) →
    CompleteFlow A → ∀ c, Trajectory A c →
      (∀ x y, c x = c y → (fun s => c (x+s)) = (fun s => c (y+s)) ∧
        Function.Periodic c (y-x)) ∧
      (∃ H : AddSubgroup ℝ, (∀ p, p ∈ H ↔ Function.Periodic c p) ∧
        DiscreteTopology H ∧ (H = ⊥ ∨ ∃ P : ℝ, 0 < P ∧ H = AddSubgroup.zmultiples P)) ∧
      Models S c

def classificationType : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold 1 a M), IsBoundaryless S → ∃ c, Models S c
end
end JointTopology.One
