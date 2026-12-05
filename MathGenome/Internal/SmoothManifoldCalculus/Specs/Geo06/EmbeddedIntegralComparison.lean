import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EmbeddedEuclideanTangent
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FormPullback
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OutwardFirstOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Integration.EmbeddedCompatibility

/-! C05.05: comparison on the induced smooth atlas of an embedded Euclidean manifold. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff

namespace Specs.Geo06.EmbeddedIntegralComparison

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.DifferentialData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BoundaryOrientationData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.ExteriorDerivativeData _root_.SmoothManifolds.FormPullbackData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.EmbeddedCalculusData
  _root_.SmoothManifolds.EmbeddedAtlasData _root_.SmoothManifolds.EmbeddedIntegrationData
  _root_.SmoothManifolds.LocalIntegrationData
open Specs.D04.C01.EuclideanInterfaces.Model (E)
open Specs.D04.C14.EmbeddedManifoldCharts.Model (IsEmbeddedManifold)
open Specs.D04.C14.ChartIndependentTangentSpaces.Model (tangentSpace)
open Specs.D04.C14.OrientationsAndChartSigns.Model
  (ManifoldOrientation PositiveManifoldOrientation)
open Specs.D04.C15.IntrinsicExteriorDerivative.Model (intrinsicExteriorDerivative)
open Specs.D04.C14.MetricTopFormsAndDensities.Model (TangentTopField)
open Specs.D04.C15.OrientedManifoldAndDensityIntegrals.Model (ContinuousTopField topSupport)
open Specs.D04.C15.GeneralizedStokes.Model
  (HasManifoldIntegral HasPositiveIntegral OutwardFirst boundaryRestriction)

abbrev induced_structure_existsType :=
  Specs.SmoothManifolds.Integration.EmbeddedCalculus.induced_structure_existsType
abbrev induced_euclidean_structure_existsType :=
  Specs.SmoothManifolds.Integration.EmbeddedCalculus.induced_euclidean_structure_existsType
abbrev common_domainType := Specs.SmoothManifolds.Integration.EmbeddedCalculus.common_domainType
universe u v

abbrev form_evaluationType :=
  Specs.SmoothManifolds.Integration.EmbeddedCalculus.form_evaluationType.{u, v}
abbrev every_chart_pullbackType :=
  Specs.SmoothManifolds.Integration.EmbeddedCalculus.every_chart_pullbackType
abbrev matching_chart_pullbackType :=
  Specs.SmoothManifolds.Integration.EmbeddedCalculus.matching_chart_pullbackType
abbrev boundary_baseType := Specs.SmoothManifolds.Integration.EmbeddedCalculus.boundary_baseType
abbrev boundary_zeroType := Specs.SmoothManifolds.Integration.EmbeddedCalculus.boundary_zeroType
abbrev boundary_geometryType := Specs.SmoothManifolds.Integration.EmbeddedCalculus.boundary_geometryType
abbrev boundary_restrictionType :=
  Specs.SmoothManifolds.Integration.EmbeddedCalculus.boundary_restrictionType
abbrev interval_comparisonType :=
  Specs.SmoothManifolds.Integration.EmbeddedCalculus.interval_comparisonType

/-- The actual Geo06 exterior derivative agrees in every degree on the common C¹ domain. -/
def exterior_derivative_comparisonType : Prop :=
  ∀ {n N : ℕ} {a : ModelKind} {M : Set (E N)}, IsEmbeddedManifold ∞ n M →
  ∀ (S : SmoothManifold n a M), IsInducedSmoothStructure S →
  ∀ (I : (p : M) → TangentSpace S p ≃ₗ[ℝ] tangentSpace 2 n M p.val),
    IsInclusionIdentification S I →
  ∀ (C : CotangentBundle S) (k : ℕ) (ξ : Field S k), IsRegularField C 1 k ξ →
    transportField S I (k + 1) (Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue C k ξ) =
      intrinsicExteriorDerivative (transportField S I k ξ)

/-- Every compactly supported continuous embedded top form comes from a unique
intrinsic compact top form under the same tangent identification. -/
def compact_top_form_liftType : Prop :=
  ∀ {n N : ℕ} {a : ModelKind} {M : Set (E N)}, IsEmbeddedManifold ∞ n M →
  ∀ (S : SmoothManifold n a M), IsInducedSmoothStructure S →
  ∀ (I : (p : M) → TangentSpace S p ≃ₗ[ℝ] tangentSpace 2 n M p.val),
    IsInclusionIdentification S I →
  ∀ η : TangentTopField 2 n M, ContinuousTopField η → IsCompact (topSupport η) →
    ∃! ξ : CompactTopForm S, transportField S I n ξ.field = η

/-- For the transported orientation, the D04 value agrees with the C05.03 integral
on every compactly supported continuous top form, including signed point sums. -/
def integral_comparisonType : Prop :=
  ∀ {n N : ℕ} {a : ModelKind} {M : Set (E N)}, IsEmbeddedManifold ∞ n M →
  ∀ (S : SmoothManifold n a M), IsInducedSmoothStructure S →
  ∀ (I : (p : M) → TangentSpace S p ≃ₗ[ℝ] tangentSpace 2 n M p.val),
    IsInclusionIdentification S I →
  ∀ (o : Orientation S),
    ∃ O : ManifoldOrientation 2 n M,
      (∀ (p : M) (b : Module.Basis (Fin n) ℝ (tangentSpace 2 n M p.val)),
        D04PositiveBasis n M O p b ↔
          IsPositive (o.val p) (exteriorPower.ιMulti ℝ n (fun j => (I p).symm (b j)))) ∧
      ∀ ξ : CompactTopForm S,
        HasManifoldIntegral 2 n O (transportField S I n ξ.field)
          (Specs.Geo06.OrientedIntegration.integralValue o ξ)

/-- The ordinary Stokes specialization constructs the intrinsic boundary, its
orientation and the boundary inclusion differential. It also exhibits the
outward-first D04 boundary and the common value of all four integrals. -/
def stokes_specializationType : Prop :=
  ∀ {d N : ℕ} {a : ModelKind} {M : Set (E N)}, IsEmbeddedManifold ∞ (d+1) M →
  ∀ (S : SmoothManifold (d+1) a M), IsInducedSmoothStructure S →
  ∀ (I : (p : M) → TangentSpace S p ≃ₗ[ℝ] tangentSpace 2 (d+1) M p.val),
    IsInclusionIdentification S I →
  ∀ (C : CotangentBundle S) (o : Orientation S),
    ∃ (B : SmoothManifold d .euclidean (intrinsicBoundary S)) (q : Orientation B),
      IsNaturalBoundary S B ∧ IsInducedOrientation o q ∧
      ∀ (ξ : Field S d), IsRegularField C 1 d ξ → IsCompact (sectionSupport ξ) →
      ∃ (hb : ∀ p : intrinsicBoundary S, p.val.val ∈
          Specs.D04.C14.EmbeddedManifoldCharts.Model.intrinsicBoundary 2 (d+1) M)
        (L : (p : intrinsicBoundary S) → TangentSpace B p →ₗ[ℝ] TangentSpace S p.val)
        (K : (p : intrinsicBoundary S) → TangentSpace B p ≃ₗ[ℝ]
          tangentSpace 2 d
            (Specs.D04.C14.EmbeddedManifoldCharts.Model.intrinsicBoundary 2 (d+1) M) p.val.val)
        (η : CompactTopForm S) (β : CompactTopForm B),
        (∀ p, IsDifferential B S Subtype.val p (L p)) ∧
        (∀ p v, (K p v).val = (I p.val (L p v)).val) ∧
        η.field = Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue C d ξ ∧
        sectionSupport η.field ⊆ sectionSupport ξ ∧
        β.field = pullbackField B S Subtype.val L ξ ∧
        transportField S I (d+1) η.field = intrinsicExteriorDerivative (transportField S I d ξ) ∧
        (∀ p : intrinsicBoundary S, transportCovector (K p) d (β.field p) =
          boundaryRestriction (transportField S I d ξ) ⟨p.val.val, hb p⟩) ∧
        Specs.Geo06.OrientedIntegration.integralValue o η =
          Specs.Geo06.OrientedIntegration.integralValue q β ∧
        ∃ O : PositiveManifoldOrientation 2 (d+1) M,
          (∀ (p : M) (b : Module.Basis (Fin (d+1)) ℝ (tangentSpace 2 (d+1) M p.val)),
            b.orientation = O.atPoint p.val p.property ↔
              IsPositive (o.val p) (exteriorPower.ιMulti ℝ (d+1)
                (fun j => (I p).symm (b j)))) ∧
          HasPositiveIntegral O (intrinsicExteriorDerivative (transportField S I d ξ))
            (Specs.Geo06.OrientedIntegration.integralValue o η) ∧
          ∃ bO : ManifoldOrientation 2 d
              (Specs.D04.C14.EmbeddedManifoldCharts.Model.intrinsicBoundary 2 (d+1) M),
            OutwardFirst d O bO ∧
            (∀ (p : intrinsicBoundary S)
              (b : Module.Basis (Fin d) ℝ (tangentSpace 2 d
                (Specs.D04.C14.EmbeddedManifoldCharts.Model.intrinsicBoundary 2 (d+1) M) p.val.val)),
              D04PositiveBasis d
                (Specs.D04.C14.EmbeddedManifoldCharts.Model.intrinsicBoundary 2 (d+1) M)
                bO ⟨p.val.val, hb p⟩ b ↔
              IsPositive (q.val p) (exteriorPower.ιMulti ℝ d (fun j => (K p).symm (b j)))) ∧
            HasManifoldIntegral 2 d bO (boundaryRestriction (transportField S I d ξ))
              (Specs.Geo06.OrientedIntegration.integralValue q β)

end Specs.Geo06.EmbeddedIntegralComparison
