import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.WeakWhitney
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace JointTopology.Arc
open SmoothManifolds ModelData RegularLevelData Filter Topology Set
noncomputable section
universe u
variable {M : Type u} [TopologicalSpace M] {a : ModelKind}

/-- Squared Euclidean radius in the finite coordinate model. -/
def radius (f : M → Euclidean 3) (p : M) : ℝ := ∑ i, (f p i)^2

/-- The quadratic form of the induced metric plus dr tensor dr, evaluated on
the velocity of a parametrization. -/
def energy (f : M → Euclidean 3) (c : ℝ → M) (t : ℝ) : ℝ :=
  (∑ i, deriv (fun s => f (c s) i) t ^ 2) + deriv (radius f ∘ c) t ^ 2

/-- Arclength coordinates given by inverse charts. Nonzero scalar derivative
in a smooth manifold chart gives local smooth invertibility. -/
def Chart (S : Manifold 1 a M) (f : M → Euclidean 3)
    (e : OpenPartialHomeomorph ℝ M) : Prop :=
  ∀ t ∈ e.source,
    (∃ d ∈ S.smoothStructure.val, e t ∈ d.source ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (d (e s)).val 0) t ∧
      deriv (fun s => (d (e s)).val 0) t ≠ 0) ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (f ∘ e) t ∧ energy f e t = 1 ∧
    |deriv (radius f ∘ e) t| ≤ 1

abbrev Atlas (M : Type u) [TopologicalSpace M] := Set (OpenPartialHomeomorph ℝ M)

/-- In every local trivialization the lifted curve has constant sign and
arclength coordinate with that slope. -/
def Straight (A : Atlas M) (c : ℝ → M) (t : ℝ) : Prop :=
  ∀ e ∈ A, c t ∈ e.target → ∃ b k : ℝ, |k| = 1 ∧
    ∀ᶠ s in 𝓝 t, b + k*s ∈ e.source ∧ c s = e (b + k*s)

def Trajectory (A : Atlas M) (c : ℝ → M) : Prop := ∀ t, Straight A c t

/-- A unit vector is represented by its unique entire trajectory with that
initial germ. Time evolution on these representatives is translation. -/
def CompleteFlow (A : Atlas M) : Prop :=
  (∀ e ∈ A, ∀ t ∈ e.source, ∀ k : ℝ, |k| = 1 →
    ∃! c : ℝ → M, Trajectory A c ∧ ∀ᶠ s in 𝓝 0, c s = e (t + k*s)) ∧
  ∀ c, Trajectory A c → Function.Surjective c ∧ ∀ h : ℝ, Trajectory A (fun t => c (h+t))

def arclengthType : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold 1 a M), IsBoundaryless S →
    ∃ T : Manifold 3 .euclidean (Euclidean 3), HasStandardEuclideanChart T ∧
    ∃ f : M → Euclidean 3, IsSmoothEmbedding S T f ∧ IsProper f ∧ IsProper (radius f) ∧
    ∃ A : Atlas M, (∀ p, ∃ e ∈ A, p ∈ e.target) ∧
      (∀ e ∈ A, Chart S f e ∧ ∀ t ∈ e.source, Straight A e t) ∧ CompleteFlow A
end
end JointTopology.Arc
