import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.Atlases

namespace Geo0701Specs

open SmoothManifolds.AtlasData

universe u v

/-- Removing two distinct points from a connected manifold locally modeled on
a real vector space of dimension at least two leaves a nonempty connected set. -/
def isConnected_compl_pairType : Prop :=
  ∀ {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [ConnectedSpace M],
    2 ≤ Module.finrank ℝ E → ∀ {p q : M}, p ≠ q → IsConnected ({p, q}ᶜ : Set M)

/-- The twice-punctured complement in a boundaryless smooth manifold, with its
given topology, is nonempty and connected. -/
def isConnected_compl_pair_smoothManifoldType : Prop :=
  ∀ {n : ℕ} {M : Type v} [TopologicalSpace M] [ConnectedSpace M],
    SmoothManifold n .euclidean M → 2 ≤ n →
      ∀ {p q : M}, p ≠ q → IsConnected ({p, q}ᶜ : Set M)

end Geo0701Specs
