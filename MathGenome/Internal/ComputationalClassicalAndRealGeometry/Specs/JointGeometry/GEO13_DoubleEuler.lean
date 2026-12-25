import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Collars
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FiniteHomology

namespace Specs.JointGeometry.GEO13_DoubleEuler

open _root_.JointGeometry.Smooth (Manifold boundary)
open _root_.JointGeometry.Homology.Specs (ordinaryEuler)
open _root_.JointGeometry.RetractFinite.Specs (FieldFinite)
open _root_.SmoothManifolds (ModelKind)
open Specs.Geo06.CollarDouble (Double)

universe u

/-- Ordinary mod-two Euler characteristic of the double of a compact smooth
manifold, including manifolds with empty intrinsic boundary. -/
def doubleEulerType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M),
    ∃ (hW : FieldFinite (ZMod 2) (TopCat.of M))
      (hD : FieldFinite (ZMod 2) (TopCat.of (Double S)))
      (hB : FieldFinite (ZMod 2) (TopCat.of (boundary S))),
      ordinaryEuler (ZMod 2) (TopCat.of (Double S)) hD =
        2 * ordinaryEuler (ZMod 2) (TopCat.of M) hW -
          ordinaryEuler (ZMod 2) (TopCat.of (boundary S)) hB

end Specs.JointGeometry.GEO13_DoubleEuler
