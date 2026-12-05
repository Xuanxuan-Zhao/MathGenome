import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Orientations.Equivalences
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleOperations
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentBundleRealization

/-! The determinant-line, local-generator and signed-chart parts of C05.01.
All fibers are formed from the intrinsic germ-derivation tangent spaces. -/

set_option autoImplicit false

namespace Specs.Geo06.ManifoldOrientations

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.BundleOperationsData

universe u

abbrev DeterminantLineType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
    SmoothManifold n a M → M → Type u
abbrev DeterminantLineValue : DeterminantLineType.{u} :=
  fun S p => DeterminantLine S p

abbrev RayFieldType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
    SmoothManifold n a M → Type u
abbrev RayFieldValue : RayFieldType.{u} := @RayField.{u}
abbrev OrientationType := RayFieldType.{u}
abbrev OrientationValue : OrientationType.{u} := @Orientation.{u}
abbrev SignedChartsType := RayFieldType.{u}
abbrev SignedChartsValue : SignedChartsType.{u} := @SignedCharts.{u}
abbrev LocalGeneratorsType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
    SmoothManifold n a M → Type (u + 1)
abbrev LocalGeneratorsValue : LocalGeneratorsType.{u} := @LocalGenerators.{u}

def determinant_finrankType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M),
    Module.finrank ℝ (DeterminantLine S p) = 1

/-- The actual top exterior power of the tangent bundle, in the original chart
domains, with the standard top-wedge coordinates. -/
def determinant_bundleType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M),
    ∃ (TB : Specs.Geo06.TangentBundleStructure.TangentBundleStructureValue S)
        (R : TangentRealization TB),
      letI := R.space.topology
      ∃ D : ExteriorBundle R.space.bundle n,
        D.modelEquiv = Specs.Geo06.SmoothBundleOperations.exteriorModelCoordinates n n ∧
        letI := D.space.topology
        ∀ (c : TangentIndex S) (p : c.val.source) (v : DeterminantLine S p.val),
          ((D.space.bundle.trivialization c) ⟨p.val, v⟩).2 =
            D.modelEquiv (determinantCoordinates TB.fiberCoordinates c.val c.property p v)

abbrev smooth_generatorsType := _root_.Specs.SmoothManifolds.Orientations.Equivalences.smooth_generatorsType.{u}
abbrev generators_orientationType := _root_.Specs.SmoothManifolds.Orientations.Equivalences.generators_orientationType.{u}
abbrev signed_chartsType := _root_.Specs.SmoothManifolds.Orientations.Equivalences.signed_chartsType.{u}
abbrev signed_orientationType := _root_.Specs.SmoothManifolds.Orientations.Equivalences.signed_orientationType.{u}
abbrev transition_jacobianType := _root_.Specs.SmoothManifolds.Orientations.Equivalences.transition_jacobianType.{u}
abbrev comparisonType := _root_.Specs.SmoothManifolds.Orientations.Equivalences.comparisonType.{u}
abbrev connected_twoType := _root_.Specs.SmoothManifolds.Orientations.Equivalences.connected_twoType.{u}
abbrev zero_dimensionType := _root_.Specs.SmoothManifolds.Orientations.Equivalences.zero_dimensionType.{u}
abbrev emptyType := _root_.Specs.SmoothManifolds.Orientations.Equivalences.emptyType.{u}

end Specs.Geo06.ManifoldOrientations
