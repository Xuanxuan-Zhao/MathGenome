import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothPartitions
import Mathlib.Topology.Maps.Proper.Basic

/-! The exhaustion assertion of GEO-06 C01.07, in the uniform and mixed
presentations of ordinary smooth manifolds. -/
namespace Specs.Geo06.SmoothProperExhaustion

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.PartitionData (ScalarSmooth)
open Specs.Geo06.SmoothAtlases (SmoothManifoldValue MixedSmoothManifoldValue)
open Specs.Geo06.SmoothPartitions (MixedScalarSmoothValue)

universe u

/-- A smooth nonnegative real function with compact closed sublevels is proper.
The uniform models include the ordinary boundary and dimension-zero cases. -/
def exists_smooth_exhaustionType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifoldValue n kind M),
    ∃ ρ : M → ℝ, ScalarSmooth S.smoothStructure.val ρ ∧
      (∀ x, 0 ≤ ρ x) ∧ (∀ c : ℝ, IsCompact {x | ρ x ≤ c}) ∧ IsProperMap ρ

/-- The same assertion in the given atlas with both kinds of charts. -/
def exists_mixed_smooth_exhaustionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : MixedSmoothManifoldValue n M),
    ∃ ρ : M → ℝ, MixedScalarSmoothValue S.smoothStructure.val ρ ∧
      (∀ x, 0 ≤ ρ x) ∧ (∀ c : ℝ, IsCompact {x | ρ x ≤ c}) ∧ IsProperMap ρ

end Specs.Geo06.SmoothProperExhaustion
