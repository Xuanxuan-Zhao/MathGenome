import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Smooth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RetractFinite

namespace Specs.JointGeometry.GEO13_FiniteHomology

open _root_.JointGeometry.Smooth (FiniteManifold Manifold)
open _root_.JointGeometry.Homology.Specs (ordinaryEuler)
open _root_.JointGeometry.RetractFinite.Specs (FieldFinite)
open _root_.SmoothManifolds (ModelKind)

universe u v

/-- The singular homology of a compact smooth manifold, allowing boundary,
is finite dimensional in each degree and vanishes in sufficiently high degrees. -/
def manifoldFiniteHomologyType : Prop :=
  ∀ (F : Type v) [Field F] {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] [CompactSpace M] (_S : Manifold n a M),
    FieldFinite F (TopCat.of M)

/-- The ordinary Euler number of a compact smooth manifold is the same over
the rationals and over the field of two elements. -/
def manifoldEulerEqType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (_S : Manifold n a M),
    ∃ (hQ : FieldFinite ℚ (TopCat.of M)) (h₂ : FieldFinite (ZMod 2) (TopCat.of M)),
      ordinaryEuler ℚ (TopCat.of M) hQ = ordinaryEuler (ZMod 2) (TopCat.of M) h₂

/-- Compact manifolds may have components of different dimensions. -/
def finiteManifoldFiniteHomologyType : Prop :=
  ∀ (F : Type v) [Field F] (A : FiniteManifold.{u}) [CompactSpace A.Carrier],
    FieldFinite F (TopCat.of A.Carrier)

/-- Coefficient independence for compact manifolds of mixed dimensions. -/
def finiteManifoldEulerEqType : Prop :=
  ∀ (A : FiniteManifold.{u}) [CompactSpace A.Carrier],
    ∃ (hQ : FieldFinite ℚ (TopCat.of A.Carrier))
      (h₂ : FieldFinite (ZMod 2) (TopCat.of A.Carrier)),
      ordinaryEuler ℚ (TopCat.of A.Carrier) hQ = ordinaryEuler (ZMod 2) (TopCat.of A.Carrier) h₂

end Specs.JointGeometry.GEO13_FiniteHomology
