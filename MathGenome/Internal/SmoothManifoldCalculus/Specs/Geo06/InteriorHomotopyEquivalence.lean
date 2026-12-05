import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.InteriorHomotopyEquivalence

namespace Specs.Geo06.InteriorHomotopyEquivalence

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData (SmoothManifold)
open _root_.SmoothManifolds.InteriorHomotopyData (InteriorHomotopyEquivalence)

universe u

/-- The intrinsic interior inclusion has a smooth homotopy inverse. The
witness includes a single deformation of the manifold from the identity
which preserves the interior throughout, ends in the interior, and
restricts to the homotopy for the other composite. Both homotopies use
local ambient extensions in the product coordinates of the closed interval. -/
def interior_inclusion_homotopy_equivalenceType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n kind M), Nonempty (InteriorHomotopyEquivalence S)

end Specs.Geo06.InteriorHomotopyEquivalence
