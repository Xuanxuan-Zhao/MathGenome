import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C12.ClassicalSurfaceStokes

open scoped RealInnerProductSpace
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C11.EuclideanVectorOperators.Model
open Specs.D04.C13.OrientedEuclideanDictionary.Model
open Specs.D04.C14.EmbeddedManifoldCharts.Model
open Specs.D04.C14.ChartIndependentTangentSpaces.Model
open Specs.D04.C14.OrientationsAndChartSigns.Model
open Specs.D04.C14.OutwardFirstBoundaryOrientation.Model
open Specs.D04.C14.MetricTopFormsAndDensities.Model
open Specs.D04.C15.GeneralizedStokes.Model
open Specs.D04.C15.OrientedManifoldAndDensityIntegrals.Model
open Specs.D04.C10.SurfaceAssembly.Model
open Specs.D04.C12.ClassicalSurfaceStokes.Model

namespace Specs.FourVolumeAnalysis.AN02.SurfaceStokes

/-- The boundary work integral has value surfaceIntegral M (curl F · N). -/
def oriented : Prop :=
  Specs.D04.C12.ClassicalSurfaceStokes.surface_stokes_orientedType

/-- The signed coefficient gives normal flux against positive area in every chart. -/
def fluxChart : Prop :=
  ∀ {M : Set (E 3)} (N : UnitNormalField M) (o : PositiveManifoldOrientation 1 2 M),
    NormalCompatible N o → ∀ (G : E 3 → E 3) (c : EmbeddedChart 1 2 3 M) (u : c.source),
    chartSign o.atPoint c u u.property *
      topCoefficient (tangentRestriction 1 2 M (beta G)) c u =
      ⟪G (c.toFun u), N.toFun (chartPoint c u)⟫ * chartDensity c u

/-- One continuous outward conormal works for all boundary charts and fields. -/
def workChart : Prop :=
  ∀ {M : Set (E 3)} (N : UnitNormalField M) (o : PositiveManifoldOrientation 1 2 M),
    NormalCompatible N o →
    ∀ bO : PositiveManifoldOrientation 1 1 (intrinsicBoundary 1 2 M),
    OutwardFirst 1 o bO →
    ∃ η : intrinsicBoundary 1 2 M → E 3, Continuous η ∧
      (∀ x : intrinsicBoundary 1 2 M, IsOutwardUnitConormal 1 1 M x (η x)) ∧
      ∀ (c : EmbeddedChart 1 1 3 (intrinsicBoundary 1 2 M)) (u : c.source),
        let x := chartPoint c u
        let τ := euclideanCross (N.toFun ⟨x, x.property.1⟩) (η x)
        let s := chartSign bO.atPoint c u u.property
        chartUnitTangent c u s = τ ∧ ‖τ‖ = 1 ∧
        ∀ F : E 3 → E 3, s * topCoefficient
          (tangentRestriction 1 1 (intrinsicBoundary 1 2 M) (alpha F)) c u =
          ⟪F (c.toFun u), τ⟫ * chartDensity c u

end Specs.FourVolumeAnalysis.AN02.SurfaceStokes
