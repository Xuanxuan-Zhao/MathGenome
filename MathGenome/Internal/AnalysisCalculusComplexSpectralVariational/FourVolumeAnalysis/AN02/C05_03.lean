import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C05_03
import MathGenome.Internal.MultivariableAnalysis.D04.C12.GaussDivergenceTheorem
import MathGenome.Internal.MultivariableAnalysis.D04.C12.ClassicalSurfaceStokes
import MathGenome.Internal.MultivariableAnalysis.D04.C12.GreenCirculationAndFlux

namespace FourVolumeAnalysis.AN02.BoundarySigns
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C02.DerivativeBridge.Model
open Specs.D04.C12.ClassicalRegularDomains.Model
open Specs.D04.C13.OrientedEuclideanDictionary.Model

theorem omega_wedge : Specs.FourVolumeAnalysis.AN02.BoundarySigns.omega_wedge :=
  @D04.Dictionary.omega_wedge

theorem alpha_coordinates : Specs.FourVolumeAnalysis.AN02.BoundarySigns.alpha_coordinates :=
  @D04.Dictionary.alpha_coordinates

theorem fluxForm_volume : Specs.FourVolumeAnalysis.AN02.BoundarySigns.fluxForm_volume :=
  @D04.Dictionary.fluxForm_volume

theorem exterior_flux_divergence : Specs.FourVolumeAnalysis.AN02.BoundarySigns.exterior_flux_divergence :=
  @D04.Dictionary.exterior_flux_divergence

theorem fluxForm_three : Specs.FourVolumeAnalysis.AN02.BoundarySigns.fluxForm_three :=
  @D04.Dictionary.fluxForm_three

theorem exterior_alpha_curl : Specs.FourVolumeAnalysis.AN02.BoundarySigns.exterior_alpha_curl :=
  @D04.Dictionary.exterior_alpha_curl

theorem omega_metricTopForm : Specs.FourVolumeAnalysis.AN02.BoundarySigns.omega_metricTopForm :=
  @D04.Dictionary.omega_metricTopForm

theorem metricTopForm_normalized : Specs.FourVolumeAnalysis.AN02.BoundarySigns.metricTopForm_normalized :=
  @D04.Dictionary.metricTopForm_normalized

theorem metricTopForm_gram : Specs.FourVolumeAnalysis.AN02.BoundarySigns.metricTopForm_gram :=
  @D04.Dictionary.metricTopForm_gram

theorem continuous_conormal : Specs.FourVolumeAnalysis.AN02.BoundarySigns.continuous_conormal :=
  @D04BoundaryOrientation.continuous_conormal

theorem boundary_orientation : Specs.FourVolumeAnalysis.AN02.BoundarySigns.boundary_orientation :=
  @D04BoundaryOrientation.boundary_orientation

theorem boundary_point_sign : Specs.FourVolumeAnalysis.AN02.BoundarySigns.boundary_point_sign :=
  @D04BoundaryOrientation.boundary_point_sign

theorem interval_endpoint_signs : Specs.FourVolumeAnalysis.AN02.BoundarySigns.interval_endpoint_signs :=
  @D04BoundaryOrientation.interval_endpoint_signs

theorem metricVolume_normalized : Specs.FourVolumeAnalysis.AN02.BoundarySigns.metricVolume_normalized :=
  @D04MetricDensity.metricVolume_normalized

theorem metricVolume_abs_density : Specs.FourVolumeAnalysis.AN02.BoundarySigns.metricVolume_abs_density :=
  @D04MetricDensity.metricVolume_abs_density

theorem boundary_flux : Specs.FourVolumeAnalysis.AN02.BoundarySigns.boundary_flux :=
  @D04.Gauss.boundary_flux

theorem boundary_tangent_cross : Specs.FourVolumeAnalysis.AN02.BoundarySigns.boundary_tangent_cross :=
  @D04.ClassicalSurfaceStokes.boundary_tangent_cross

theorem boundary_tangent_normal : Specs.FourVolumeAnalysis.AN02.BoundarySigns.boundary_tangent_normal :=
  @D04.Green.boundary_tangent_normal

theorem planarRotation : Specs.FourVolumeAnalysis.AN02.BoundarySigns.planarRotation :=
  D04.Green.unit_normal_rotation

theorem holeOrientation : Specs.FourVolumeAnalysis.AN02.BoundarySigns.holeOrientation := by
  intro ρ x τ σ ν μ
  have h : μ = -ν := by
    simp [μ, ν, normalFromDefining, scalarGradient, gradient, fderiv_neg]
  refine ⟨h, ?_⟩
  intro hn ht hs hnt hms hpt hps
  have hm : ‖μ‖ = 1 := by rw [h, norm_neg, hn]
  obtain ⟨t₀,t₁⟩ := D04.Green.unit_normal_rotation ν τ hn ht hnt hpt
  obtain ⟨s₀,s₁⟩ := D04.Green.unit_normal_rotation μ σ hm hs hms hps
  ext i
  fin_cases i
  · simp [s₀, t₀, h]
  · simp [s₁, t₁, h]

end FourVolumeAnalysis.AN02.BoundarySigns
