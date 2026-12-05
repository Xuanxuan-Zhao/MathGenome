import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothPartitions

/-! The closed zero-set assertion of GEO-06 C01.07. -/
namespace Specs.Geo06.SmoothClosedZeroSets

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.PartitionData (ScalarSmooth)
open Specs.Geo06.SmoothAtlases (SmoothManifoldValue MixedSmoothManifoldValue)
open Specs.Geo06.SmoothPartitions (MixedScalarSmoothValue)
open Set

universe u

/-- A closed set in a manifold presented in one model kind is the exact zero
set of a nonnegative smooth real-valued function. -/
def exists_smooth_nonnegative_zero_setType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifoldValue n a M) (A : Set M), IsClosed A →
      ∃ h : M → ℝ, ScalarSmooth S.smoothStructure.val h ∧
        (∀ x, 0 ≤ h x) ∧ h ⁻¹' {0} = A

/-- The same conclusion for an atlas with both Euclidean and half-space
charts, using ambient smooth extensions in the given charts. -/
def exists_mixed_smooth_nonnegative_zero_setType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : MixedSmoothManifoldValue n M) (A : Set M), IsClosed A →
      ∃ h : M → ℝ, MixedScalarSmoothValue S.smoothStructure.val h ∧
        (∀ x, 0 ≤ h x) ∧ h ⁻¹' {0} = A

end Specs.Geo06.SmoothClosedZeroSets
