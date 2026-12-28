import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.SurfaceStokes
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C05_03

open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.OrientedEuclideanDictionary.Model
open Specs.D04.C14.OrientationsAndChartSigns.Model
open Specs.D04.C15.OrientedManifoldAndDensityIntegrals.Model
open Specs.D04.C12.ClassicalSurfaceStokes.Model

namespace FourVolumeAnalysis.AN02.SurfaceStokes

theorem oriented : Specs.FourVolumeAnalysis.AN02.SurfaceStokes.oriented :=
  D04.ClassicalSurfaceStokes.surface_stokes_oriented

theorem fluxChart : Specs.FourVolumeAnalysis.AN02.SurfaceStokes.fluxChart := by
  intro M N o ho G c u
  rw [ho c u]
  exact (D04SurfaceAssembly.normal_chart_sign o.manifold N c u).2.2 (fun x : M => G x)

theorem workChart : Specs.FourVolumeAnalysis.AN02.SurfaceStokes.workChart := by
  intro M N o ho bO hout
  obtain ⟨η, hc, hη, hpos⟩ := hout
  refine ⟨η, hc, hη, ?_⟩
  intro c u x τ s
  obtain ⟨b, hb, ht⟩ := D04.ClassicalSurfaceStokes.chart_unit_tangent_positive bO c u
  have hcross : (b 0).val = τ :=
    BoundarySigns.boundary_tangent_cross N o ho x (η x) (hη x) b
      ((hpos x b.toBasis).mp hb)
  have he : chartUnitTangent c u s = τ := ht.symm.trans hcross
  refine ⟨he, ?_, ?_⟩
  · rw [← hcross]
    exact b.norm_eq_one 0
  · intro F
    rw [← he, D04.ClassicalSurfaceStokes.boundary_work_coefficient]
    exact (D04.ClassicalSurfaceStokes.boundary_chart_speed c u s F).1

end FourVolumeAnalysis.AN02.SurfaceStokes
