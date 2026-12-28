import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.Divergence
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.SurfaceStokes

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

open Specs.D04.C02.DerivativeInterfaces.Model
open Specs.D04.C15.DirectedSubstitution.Model

namespace Specs.FourVolumeAnalysis.AN02

def gauss : Prop := Divergence.gauss

def gauss_endpoints : Prop := Divergence.gauss_endpoints

/-- For every signed partition used to compute boundary work, integrate
the scalar product with N × η against the unsigned length density. -/
def classical_surface_stokes : Prop :=
  ∀ {M : Set (E 3)} (N : UnitNormalField M)
    (o : PositiveManifoldOrientation 1 2 M), NormalCompatible N o → IsCompact M →
    ∀ (O : Set (E 3)) (F : E 3 → E 3), IsOpen O → M ⊆ O → CrOn 1 O F →
    let B := intrinsicBoundary 1 2 M
    let I := surfaceIntegral M (fun x => ⟪curl F x, N.toFun x⟫)
    ∃ bO : PositiveManifoldOrientation 1 1 B, OutwardFirst 1 o bO ∧
      HasBoundaryWorkIntegral bO F I ∧
      ∃ η : B → E 3, Continuous η ∧
        (∀ x : B, IsOutwardUnitConormal 1 1 M x (η x)) ∧
        let τ := fun x : B => euclideanCross (N.toFun ⟨x, x.property.1⟩) (η x)
        ∀ P : SignedChartPartition bO (topSupport (tangentRestriction 1 1 B (alpha F))),
          I = ∑ i, coefficientIntegral (localizedDensityCoefficient
            (fun x : B => ⟪F x, τ x⟫) (P.chart i) (P.weight i))

end Specs.FourVolumeAnalysis.AN02
