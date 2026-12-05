import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.RegularDomains
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.DomainDefiningFunctions

/-! The global defining-function assertion of GEO-06 C06.05. -/
namespace Specs.Geo06.RegularDomainDefiningFunctions

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.RegularDomainData
open Specs.Geo06.EmbeddedSubmanifoldSlices (asMixed)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue mixedManifoldInteriorValue)
open Specs.Geo06.ManifoldMapClasses (IsContDiffEmbeddedInclusionValue IsRegularValueValue)
open Set

universe u

/-- The ambient smooth structure is fixed. The domain has its given C^r atlas on
the subspace, and the scalar target is the usual global real coordinate. -/
def exists_defining_functionType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    (T : SmoothManifold n b M) (D : Set M) (r : ℕ∞) {A : Set (ModelChart n a D)},
    1 ≤ r → IsContDiffAtlas r A →
    mixedIntrinsicBoundaryValue (asMixed T.smoothStructure.val) = ∅ →
    IsClosed D → IsContDiffEmbeddedInclusionValue A T.smoothStructure.val r →
    ∃ f : M → ℝ,
      ManifoldContDiff r T.smoothStructure.val {realChart} f ∧
      D = sublevel f ∧ frontier D = f ⁻¹' {0} ∧
      IsRegularValueValue T.smoothStructure.val {realChart} f 0 ∧
      (Subtype.val : D → M) '' mixedManifoldInteriorValue (asMixed A) = {x | f x < 0} ∧
      (Subtype.val : D → M) '' mixedIntrinsicBoundaryValue (asMixed A) = f ⁻¹' {0} ∧
      interior D = {x | f x < 0} ∧
      (∀ x ∉ D, 0 < f x) ∧
      (IsCompact D → ∀ c : ℝ, IsCompact {x | f x ≤ c})

/-- The smooth specialization in the original smooth-manifold interface. -/
abbrev exists_smooth_defining_functionType : Prop :=
  Specs.SmoothManifolds.Ch03.DomainDefiningFunctions.exists_defining_functionType.{u}

end Specs.Geo06.RegularDomainDefiningFunctions
