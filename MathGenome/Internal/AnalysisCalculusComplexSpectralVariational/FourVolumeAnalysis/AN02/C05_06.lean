import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C05_06
import MathGenome.Internal.MultivariableAnalysis.D04.C12.IntegrationByPartsAndGreenIdentities

open Filter Topology
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C02.DerivativeBridge.Model
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C11.EuclideanVectorOperators.Model

namespace FourVolumeAnalysis.AN02.Green

theorem coordinates : Specs.FourVolumeAnalysis.AN02.Green.coordinates := by
  intro n U u hU hu x hx
  exact ⟨D04.gradient_coordinates U u x hU
    ((D04.crOn_iff_contDiffOn 1 U u hU).mpr (hu.of_le (by norm_num))) hx,
    D04.laplacian_coordinates U u x hU ((D04.crOn_iff_contDiffOn 2 U u hU).mpr hu) hx⟩

theorem first : Specs.FourVolumeAnalysis.AN02.Green.first :=
  D04.GreenIdentities.first_green

theorem second : Specs.FourVolumeAnalysis.AN02.Green.second :=
  D04.GreenIdentities.second_green

theorem compactEnergy : Specs.FourVolumeAnalysis.AN02.Green.compactEnergy := by
  intro d D hD u hu hk
  let z := zeroExtension (fun x : D => u x)
  obtain ⟨hz, hi, hj, he⟩ := D04.GreenIdentities.compact_energy hD u hu hk
  have agree : ∀ x ∈ D, z x = u x ∧ scalarGradient z x = scalarGradient u x ∧
      laplacian z x = laplacian u x := by
    intro x hx
    have h : z =ᶠ[𝓝 x] u := by
      filter_upwards [hD.isOpen.mem_nhds hx] with y hy
      exact D04.JordanRegions.zeroExtension_apply (fun x : D => u x) ⟨y, hy⟩
    have hg : scalarGradient z =ᶠ[𝓝 x] scalarGradient u := h.gradient
    refine ⟨h.eq_of_nhds, hg.eq_of_nhds, ?_⟩
    have hd : fderiv ℝ (scalarGradient z) x = fderiv ℝ (scalarGradient u) x :=
      hg.fderiv_eq
    exact congrArg (fun A : E (d+1) →L[ℝ] E (d+1) =>
      LinearMap.trace ℝ (E (d+1)) A.toLinearMap) hd
  have h₁ : (fun x : D => u x * laplacian u x) = fun x : D => z x * laplacian z x := by
    funext x
    obtain ⟨ha, _, hb⟩ := agree x x.property
    rw [ha, hb]
  have h₂ : (fun x : D => ‖scalarGradient u x‖ ^ 2) =
      fun x : D => ‖scalarGradient z x‖ ^ 2 := by
    funext x
    rw [(agree x x.property).2.1]
  refine ⟨hz, agree, ?_⟩
  rw [h₁, h₂]
  exact ⟨hi, hj, he⟩

end FourVolumeAnalysis.AN02.Green
