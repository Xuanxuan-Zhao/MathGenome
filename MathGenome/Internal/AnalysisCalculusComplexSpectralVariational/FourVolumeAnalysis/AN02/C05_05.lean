import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C05_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.Divergence
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.SurfaceStokes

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

namespace FourVolumeAnalysis.AN02

theorem gauss : Specs.FourVolumeAnalysis.AN02.gauss := Divergence.gauss

theorem gauss_endpoints : Specs.FourVolumeAnalysis.AN02.gauss_endpoints :=
  Divergence.gauss_endpoints

theorem classical_surface_stokes : Specs.FourVolumeAnalysis.AN02.classical_surface_stokes := by
  intro M N o ho hM O F hO hsub hF B I
  obtain ⟨bO, hout, _, hw⟩ := SurfaceStokes.oriented N o ho hM O F hO hsub hF
  obtain ⟨η, hc, hη, hchart⟩ := SurfaceStokes.workChart N o ho bO hout
  refine ⟨bO, hout, hw, η, hc, hη, ?_⟩
  intro τ P
  obtain ⟨hi, he⟩ := hw.2.2.2 P
  refine he.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  refine (D04.ManifoldIntegralIndependence.coefficientIntegral_smul
    (P.sign i).val (hi i)).symm.trans ?_
  apply congrArg coefficientIntegral
  funext u
  have h : chartSign bO.atPoint (P.chart i) u u.property * workCoefficient F (P.chart i) u =
      ⟪F ((P.chart i).toFun u), τ (chartPoint (P.chart i) u)⟫ * chartDensity (P.chart i) u :=
    (hchart (P.chart i) u).2.2 F
  rw [P.agrees i u] at h
  rw [mul_left_comm, h]
  rfl

end FourVolumeAnalysis.AN02
