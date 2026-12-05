import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TwistedFormsOnOrientationCover
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DensityIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedIntegration

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.DensityCoverIntegral

open _root_.SmoothManifolds (ModelKind SmoothManifold)
open _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.OrientationCoverData
  _root_.SmoothManifolds.MetricVolumeData _root_.SmoothManifolds.DensityIntegrationData
  _root_.SmoothManifolds.LocalIntegrationData
open Specs.Geo06.TwistedFormsOnOrientationCover

universe u

/-- The unsigned integral equals half the canonically oriented integral of the
corresponding form on the actual orientation double cover. -/
def integral_eq_half_coverType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (P : Cover S) (o : Orientation P.manifold),
    IsTautologicalOrientation P.manifold o →
    ∀ (e : ∀ p, DensityLine S p ≃ₗ[ℝ] ↥(twistedFiberValue S n p)),
      (∀ p (ρ : DensityLine S p) (r : DeterminantRay S p) (v : DeterminantLine S p),
        IsPositive r v → pairing p ((e p ρ).val r) v = ρ.val v) →
    ∀ (I : CompactDensity S → ℝ), IsDensityIntegral I →
    ∀ ρ : CompactDensity S, ∃ α : CompactTopForm P.manifold,
      α.field = liftValue P (fun p => e p (ρ.field p)) ∧
      I ρ = (1 / 2 : ℝ) * OrientedIntegration.integralValue o α

end Specs.Geo06.DensityCoverIntegral
