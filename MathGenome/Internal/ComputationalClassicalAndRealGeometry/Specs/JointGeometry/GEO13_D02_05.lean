import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FiniteHomology

namespace Specs.JointGeometry.GEO13_D02_05

open _root_.JointGeometry.Smooth (FiniteManifold Manifold boundary)
open _root_.JointGeometry.Homology.Specs (ordinaryEuler)
open _root_.JointGeometry.RetractFinite.Specs (FieldFinite)
open _root_.SmoothManifolds (ModelKind)

universe u

/-- The ordinary Euler characteristic of the intrinsic boundary of a compact
smooth manifold is even, in every dimension and model kind. -/
def boundaryEulerEvenType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M),
    ∃ h : FieldFinite (ZMod 2) (TopCat.of (boundary S)),
      Even (ordinaryEuler (ZMod 2) (TopCat.of (boundary S)) h)

/-- The same parity statement for a compact finite union of smooth pieces of
possibly different dimensions, with the subspace topology on its boundary. -/
def finiteBoundaryEulerEvenType : Prop :=
  ∀ (A : FiniteManifold.{u}) [CompactSpace A.Carrier],
    ∃ h : FieldFinite (ZMod 2) (TopCat.of A.boundary),
      Even (ordinaryEuler (ZMod 2) (TopCat.of A.boundary) h)

end Specs.JointGeometry.GEO13_D02_05
