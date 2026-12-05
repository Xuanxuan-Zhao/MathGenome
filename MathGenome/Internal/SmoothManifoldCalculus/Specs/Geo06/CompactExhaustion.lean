import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldModels
import Mathlib.Topology.Compactness.Compact

/-! The compact exhaustion assertion of GEO-06 C01.01. -/

namespace Specs.Geo06.CompactExhaustion

open Set
open _root_.SmoothManifolds (ModelKind)
open Specs.Geo06.ManifoldModels (TopologicalManifoldValue)

universe u

/-- The compact sets are nested in the next interior, and the interiors at
positive indices cover the manifold. No nonemptiness is assumed. -/
def exists_compact_exhaustionType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M],
    TopologicalManifoldValue n kind M →
      ∃ K : ℕ → Set M,
        (∀ j, IsCompact (K j)) ∧
        (∀ j, K j ⊆ interior (K (j + 1))) ∧
        (⋃ (j : ℕ) (_ : 1 ≤ j), interior (K j)) = univ

end Specs.Geo06.CompactExhaustion
