import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C05_02
import MathGenome.Internal.MultivariableAnalysis.D04.C10.Reparametrization

noncomputable section
open Set D04 D04.AreaIntegral D04.PatchGeometryGram D04.Reparametrization
open scoped RealInnerProductSpace
namespace FourVolumeAnalysis.AN02.Patches

theorem rankCriterion : Specs.FourVolumeAnalysis.AN02.Patches.rankCriterion := by
  intro n U φ
  exact regular_rank (U := U) (φ := φ)

theorem scalarArea : Specs.FourVolumeAnalysis.AN02.Patches.scalarArea := by
  intro n U D φ hφ hD hJ hDU f hf
  exact ⟨area_integrable hφ hD hJ hDU f hf, rfl⟩

theorem densityThree : Specs.FourVolumeAnalysis.AN02.Patches.densityThree := by
  intro U φ hφ x hx
  let A := (fderiv ℝ φ x).toLinearMap
  exact ⟨gram_cross A, (cross_rank A).mpr (hφ.2.2 x hx),
    (normal_choices hφ x hx _).mpr (Or.inl rfl)⟩

theorem signedFlux : Specs.FourVolumeAnalysis.AN02.Patches.signedFlux := by
  intro U D φ hφ hD hJ hDU F hF
  have hi := flux_integrable hφ hD hJ hDU F hF
  exact ⟨hi, normal_flux_integrable hφ hDU F hi, (flux_eq_normal_integral hφ hDU F).symm⟩

theorem changeOfParameters : Specs.FourVolumeAnalysis.AN02.Patches.changeOfParameters :=
  ⟨@regular_comp, @jordan_image, @patchGram_comp, @patchJacobian_comp,
    @area_substitution, @areaVector_comp, @flux_reversing, @fixed_normal_flux,
    @image_data_extension⟩

theorem transportedFlux : Specs.FourVolumeAnalysis.AN02.Patches.transportedFlux := by
  intro U φ hφ e he hei hU S hS hJ hSU F N hdata
  obtain ⟨hK, hT⟩ := jordan_image e he hei hS hJ hSU
  have hsub : e '' S ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hU (e.map_source (hSU hx))
  let g : e '' S → ℝ := fun x => ⟪F (φ x), N x⟫ * patchJacobian φ x
  have hi : JordanRegions.RegionIntegrable g := by
    rcases hdata with ⟨hF, hN⟩ | hi
    · have hc : ContinuousOn (F ∘ φ) (e '' S) :=
        hF.comp (hφ.2.1.continuousOn.mono hsub) (mapsTo_image φ _)
      exact region_integrable_of_continuous hK hT g
        (continuousOn_iff_continuous_domRestrict.mp
          ((hc.inner hN).mul ((continuousOn_patchJacobian hφ).mono hsub)))
    · exact hi
  have hw := RegionSubstitution.region_substitution e he hei S hJ
    (by rwa [hS.isClosed.closure_eq]) (by rwa [hS.isClosed.closure_eq]) g hi.1
  have hid : (fun x : S =>
      g ⟨e x, mem_image_of_mem e x.property⟩ * |(fderiv ℝ e x).det|) =
      (fun x : S => ⟪F (φ (e x)), N (e x)⟫ * patchJacobian (φ ∘ e) x) := by
    funext x
    dsimp only [g]
    rw [patchJacobian_comp hφ e he hU (hSU x.property), mul_assoc, mul_comm (patchJacobian φ (e x))]
  dsimp only at hw
  rw [hid] at hw
  exact ⟨hw.2.1.mp hi, hi, (hw.2.2 (Or.inl hi)).symm⟩

end FourVolumeAnalysis.AN02.Patches
