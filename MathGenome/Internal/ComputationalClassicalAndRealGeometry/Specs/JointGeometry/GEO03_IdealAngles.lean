import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_KleinTriangle

/-! The rescaled Klein metric and limits of the three vertex angles. -/

set_option autoImplicit false

namespace JointGeometry.IdealAnglesSpecs

open Filter P202.HyperboloidData KleinTriangleSpecs
open scoped Topology

def tangentPairing_scaledType : Prop :=
  ∀ x : Spatial 2, x ∈ openDisk → ∀ u v : Spatial 2,
    (1 - spatialDot x x) ^ 2 * tangentPairing x u v =
      (1 - spatialDot x x) * spatialDot u v + spatialDot x u * spatialDot x v

/-- Finite triangles converging vertex by vertex to a noncollinear closed-disk
triangle have the corresponding angle limits, with zero at ideal vertices. -/
def angle_tendstoType : Prop :=
  ∀ {ι : Type} (l : Filter ι) (T : ι → Triangle) (L : Triangle),
    (∀ᶠ a in l, ∀ i, (T a).vertex i ∈ openDisk) →
    (∀ i, Tendsto (fun a => (T a).vertex i) l (𝓝 (L.vertex i))) →
    ∀ i, Tendsto (fun a => angle (T a) i) l (𝓝 (angle L i))

end JointGeometry.IdealAnglesSpecs
