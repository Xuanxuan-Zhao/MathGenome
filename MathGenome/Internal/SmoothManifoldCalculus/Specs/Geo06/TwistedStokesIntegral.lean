import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DensityCoverIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrdinaryStokes

/-! The integral step of twisted Stokes, given the comparison of the boundary covers. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.TwistedStokesIntegral

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BoundaryOrientationData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.DifferentialData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.OrientationCoverData
  _root_.SmoothManifolds.OrientationProductData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.MetricVolumeData
  _root_.SmoothManifolds.DensityIntegrationData
open Specs.Geo06.TwistedFormsOnOrientationCover

universe u

/-- Given the outward-first comparison upstairs and its compatibility with restriction,
ordinary Stokes implies equality of the density integrals. Both densities are recovered
by pairing the corresponding twisted top field with positive determinant vectors. -/
def stokes_of_boundary_comparisonType : Prop :=
  DensityCoverIntegral.integral_eq_half_coverType.{u} →
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) a M) (C : CotangentBundle S)
    (B : SmoothManifold n .euclidean (intrinsicBoundary S)), IsNaturalBoundary S B →
  ∀ (P : Cover S) (Q : Cover B) (o : Orientation P.manifold) (q : Orientation Q.manifold),
    IsTautologicalOrientation P.manifold o → IsTautologicalOrientation Q.manifold q →
  ∀ (D : SmoothManifold n .euclidean (intrinsicBoundary P.manifold))
    (hD : IsNaturalBoundary P.manifold D) (t : Orientation D), IsInducedOrientation o t →
  ∀ (F : Diffeomorph D.smoothStructure.val Q.manifold.smoothStructure.val),
    (∀ (E : ∀ z, TangentSpace D z ≃ₗ[ℝ] TangentSpace Q.manifold (F.toEquiv z)),
      (∀ z, IsDifferential D Q.manifold F.toEquiv z (E z).toLinearMap) →
      ∀ z, Module.Ray.map (determinantMap n (E z)) (t.val z) = q.val (F.toEquiv z)) →
  ∀ (I : CompactDensity S → ℝ), IsDensityIntegral I →
  ∀ (J : CompactDensity B → ℝ), IsDensityIntegral J →
  ∀ (β : TwistedField S n), IsTwistedRegular C ⊤ n β → IsCompact (twistedSupport β) →
  ∀ (θ : TwistedField B n),
    FormPullback.smoothPullbackValue D Q.manifold F.toEquiv F.contDiff_toFun (liftValue Q θ) =
      FormPullback.smoothPullbackValue D P.manifold Subtype.val hD.1 (liftValue P β) →
  ∃ (η : TwistedField S (n + 1)) (μ : CompactDensity S) (ν : CompactDensity B),
    IsTwistedDerivative C β η ∧
    (∀ p r v, IsPositive r v → pairing p ((η p).val r) v = (μ.field p).val v) ∧
    (∀ p r v, IsPositive r v → pairing p ((θ p).val r) v = (ν.field p).val v) ∧
    I μ = J ν

end Specs.Geo06.TwistedStokesIntegral
