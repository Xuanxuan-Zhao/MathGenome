import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Orientations.DoubleCover

/-! The covering-space construction of C05.02. The shared cover space is the
dependent sum of the actual determinant rays. Its topology is fixed by the
local ray sections before any covering or smooth structure is proved. -/

namespace Specs.Geo06.OrientationDoubleCover

open _root_.SmoothManifolds _root_.SmoothManifolds.AtlasData

universe u

/-- A point of the cover is a point of the base with a ray in its tangent determinant. -/
abbrev SpaceType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
    SmoothManifold n a M → Type u

abbrev SpaceValue : SpaceType.{u} := @_root_.SmoothManifolds.OrientationCoverData.Space.{u}

/-- The projection forgets the choice of ray. -/
abbrev projectionType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M), SpaceValue S → M

abbrev projectionValue : projectionType.{u} :=
  @_root_.SmoothManifolds.OrientationCoverData.projection.{u}

/-- Each projection fiber consists of two distinct orientations, also in dimension zero. -/
abbrev two_sheetsType : Prop :=
  _root_.Specs.SmoothManifolds.Orientations.DoubleCover.two_sheetsType.{u}

/-- The smooth covering structure on the given topology is the maximal
extension of the lifted atlas. It has the pulled-back intrinsic boundary. -/
abbrev constructionType : Prop :=
  _root_.Specs.SmoothManifolds.Orientations.DoubleCover.constructionType.{u}

/-- The canonical orientation upstairs transports to the ray specified by
each point under the determinant of the projection differential. -/
abbrev canonical_orientationType : Prop :=
  _root_.Specs.SmoothManifolds.Orientations.DoubleCover.canonical_orientationType.{u}

/-- Negating the ray is the smooth deck involution and reverses the canonical
orientation under its differential. -/
abbrev deckType : Prop :=
  _root_.Specs.SmoothManifolds.Orientations.DoubleCover.deckType.{u}

end Specs.Geo06.OrientationDoubleCover
