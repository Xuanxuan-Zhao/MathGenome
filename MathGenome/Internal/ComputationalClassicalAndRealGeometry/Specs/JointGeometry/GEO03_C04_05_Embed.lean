import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Space
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CoordinatePlane

namespace JointGeometry.CoordinateSpaceSpec

/-- Spatial incidence from one-, two-, and three-dimensional vector subspaces. -/
abbrev incidence (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] :
    SpaceIncidence where
  toIncidenceStructure := CoordinatePlaneSpec.incidence K V
  Plane := {W : Submodule K V // Module.finrank K W = 3}
  PointInPlane p W := p.submodule ≤ W.val
  LineInPlane L W := L.val ≤ W.val

/-- The projective plane of a right division ring embeds as the full plane
with homogeneous coordinate zero at index zero in the right coordinate four-space. -/
def rightEmbeds : Prop :=
  ∀ (D : Type*) [DivisionRing D] (P : ProjectivePlane),
    P.toIncidenceStructure = CoordinatePlaneSpec.incidence Dᵐᵒᵖ (Fin 3 → D) →
    ∃ (S : ProjectiveSpace3) (e : PlaneEmbedding P S)
      (h : S.toSpaceIncidence = incidence Dᵐᵒᵖ (Fin 4 → D)),
      (cast (congrArg SpaceIncidence.Plane h) e.plane).val =
        (LinearMap.proj (R := Dᵐᵒᵖ) (φ := fun _ : Fin 4 => D) 0).ker

end JointGeometry.CoordinateSpaceSpec
