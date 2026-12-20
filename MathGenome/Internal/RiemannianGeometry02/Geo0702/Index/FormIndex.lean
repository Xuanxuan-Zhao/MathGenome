import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.FormIndex

namespace Geo0702.Index.FormIndex

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- The subspace of vectors pairing to zero with every vector. -/
abbrev radical (B : LinearMap.BilinForm ℝ V) : Submodule ℝ V :=
  Specs.Geo0702.Index.FormIndex.radical B

/-- The dimension of the radical. -/
noncomputable abbrev nullity (B : LinearMap.BilinForm ℝ V) : Cardinal.{u} :=
  Specs.Geo0702.Index.FormIndex.nullity B

/-- The supremum of the finite dimensions of negative-definite subspaces. -/
noncomputable abbrev index (B : LinearMap.BilinForm ℝ V) : ℕ∞ :=
  Specs.Geo0702.Index.FormIndex.index B

end Geo0702.Index.FormIndex
