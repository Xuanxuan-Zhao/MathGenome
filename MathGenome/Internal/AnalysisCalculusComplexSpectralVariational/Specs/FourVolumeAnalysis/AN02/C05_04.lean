import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C12.GreenCirculationAndFlux

namespace Specs.FourVolumeAnalysis.AN02.Green
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C12.ClassicalRegularDomains.Model
open Specs.D04.C12.RegularDomainRiemannManifoldBridge.Model
open Specs.D04.C12.GreenCirculationAndFlux.Model
open Specs.D04.C14.EmbeddedManifoldCharts.Model
open Specs.D04.C14.ChartIndependentTangentSpaces.Model
open Specs.D04.C14.GraphTransitionsAndIntrinsicBoundary.Model
open Specs.D04.C14.OrientationsAndChartSigns.Model
open Specs.D04.C14.OutwardFirstBoundaryOrientation.Model
open Specs.D04.C15.GeneralizedStokes.Model
open Specs.D04.C15.OrientedManifoldAndDensityIntegrals.Model

/-- Chart velocities need not be unit vectors. -/
def lineCoefficients : Prop :=
  ∀ {M : Set (E 2)} (P Q : E 2 → ℝ) (c : EmbeddedChart 1 1 2 M) (u : c.source),
    let v := chartDifferential c u (standardBasis 1 0)
    topCoefficient (tangentRestriction 1 1 M (circulationForm P Q)) c u =
      P (c.toFun u) * v 0 + Q (c.toFun u) * v 1 ∧
    topCoefficient (tangentRestriction 1 1 M (planarFluxForm P Q)) c u =
      P (c.toFun u) * v 1 - Q (c.toFun u) * v 0

/-- The positive unit tangent is (-ν₂,ν₁) on the entire frontier.
Directed flux restricts to scalar outward flux times oriented arclength. -/
def boundaryIdentities : Prop :=
  Specs.D04.C12.GreenCirculationAndFlux.boundary_tangent_normalType ∧
  Specs.D04.C12.GreenCirculationAndFlux.flux_field_identificationType

/-- Both formulas use the same boundary orientation and ordinary region
integrals on D. P and Q are ambient representatives on U. -/
def green : Prop :=
  ∀ {D : Set (E 2)} (hD : IsClassicalRegularDomain D)
    (U : Set (E 2)) (P Q : E 2 → ℝ),
    IsOpen U → closure D ⊆ U → ContDiffOn ℝ 1 P U → ContDiffOn ℝ 1 Q U →
    ∃ (hb : intrinsicBoundary 1 2 (closure D) = frontier D)
      (o : PositiveManifoldOrientation 1 2 (closure D))
      (bO : PositiveManifoldOrientation 1 1 (intrinsicBoundary 1 2 (closure D))),
      IsAmbientOrientation o ∧ OutwardFirst 1 o bO ∧
      RegionIntegrable (fun x : D => circulationDensity P Q x) ∧
      RegionIntegrable (fun x : D => divergenceDensity P Q x) ∧
      HasPositiveIntegral bO
        (tangentRestriction 1 1 (intrinsicBoundary 1 2 (closure D)) (circulationForm P Q))
        (regionIntegral (fun x : D => circulationDensity P Q x)) ∧
      HasPositiveIntegral bO
        (tangentRestriction 1 1 (intrinsicBoundary 1 2 (closure D)) (planarFluxForm P Q))
        (regionIntegral (fun x : D => divergenceDensity P Q x)) ∧
      HasPositiveIntegral bO (normalFluxField hD hb bO P Q)
        (regionIntegral (fun x : D => divergenceDensity P Q x))

end Specs.FourVolumeAnalysis.AN02.Green
