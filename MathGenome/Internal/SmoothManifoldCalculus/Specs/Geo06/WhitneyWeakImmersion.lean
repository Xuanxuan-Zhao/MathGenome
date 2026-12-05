import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.WhitneyProjectionDirections

/-! The smooth immersion clause of GEO-06 C06.09. -/

namespace Specs.Geo06.WhitneyWeakImmersion

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open Specs.Geo06.SmoothAtlases (MixedSmoothManifoldValue)
open Specs.Geo06.WhitneyProjectionDirections
  (IsContDiffImmersionIntoValue IsMixedContDiffImmersionIntoValue)

universe u

/-- A smooth immersion into exactly `2 * n` coordinates for either ordinary model.
The immersion predicate tests the full tangent space, including in dimension zero. -/
def exists_immersionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M),
    ∃ f : M → Euclidean (2 * n), IsContDiffImmersionIntoValue ⊤ S.smoothStructure.val f

/-- The immersion on an atlas containing both kinds of ordinary charts. -/
def exists_mixed_immersionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : MixedSmoothManifoldValue n M),
    ∃ f : M → Euclidean (2 * n), IsMixedContDiffImmersionIntoValue ⊤ S.smoothStructure.val f

end Specs.Geo06.WhitneyWeakImmersion
