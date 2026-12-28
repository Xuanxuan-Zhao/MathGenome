import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C12.GaussDivergenceTheorem
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C12.ClassicalSurfaceStokes
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C12.GreenCirculationAndFlux

namespace Specs.FourVolumeAnalysis.AN02.BoundarySigns
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C12.ClassicalRegularDomains.Model
open Specs.D04.C13.OrientedEuclideanDictionary.Model

-- Reuse the independent propositions over the shared D04 models.
def omega_wedge : Prop := Specs.D04.C13.OrientedEuclideanDictionary.omega_wedgeType
def alpha_coordinates : Prop := Specs.D04.C13.OrientedEuclideanDictionary.alpha_coordinatesType
def fluxForm_volume : Prop := Specs.D04.C13.OrientedEuclideanDictionary.fluxForm_volumeType
def exterior_flux_divergence : Prop := Specs.D04.C13.OrientedEuclideanDictionary.exterior_flux_divergenceType
def fluxForm_three : Prop := Specs.D04.C13.OrientedEuclideanDictionary.fluxForm_threeType
def exterior_alpha_curl : Prop := Specs.D04.C13.OrientedEuclideanDictionary.exterior_alpha_curlType
def omega_metricTopForm : Prop := Specs.D04.C13.OrientedEuclideanDictionary.omega_metricTopFormType
def metricTopForm_normalized : Prop := Specs.D04.C13.OrientedEuclideanDictionary.metricTopForm_normalizedType.{0}
def metricTopForm_gram : Prop := Specs.D04.C13.OrientedEuclideanDictionary.metricTopForm_gramType.{0}
def continuous_conormal : Prop := Specs.D04.C14.OutwardFirstBoundaryOrientation.continuous_conormalType
def boundary_orientation : Prop := Specs.D04.C14.OutwardFirstBoundaryOrientation.boundary_orientationType
def boundary_point_sign : Prop := Specs.D04.C14.OutwardFirstBoundaryOrientation.boundary_point_signType
def interval_endpoint_signs : Prop := Specs.D04.C14.OutwardFirstBoundaryOrientation.interval_endpoint_signsType
def metricVolume_normalized : Prop := Specs.D04.C14.MetricTopFormsAndDensities.metricVolume_normalizedType
def metricVolume_abs_density : Prop := Specs.D04.C14.MetricTopFormsAndDensities.metricVolume_abs_densityType
def boundary_flux : Prop := Specs.D04.C12.GaussDivergenceTheorem.boundary_fluxType
def boundary_tangent_cross : Prop := Specs.D04.C12.ClassicalSurfaceStokes.boundary_tangent_crossType
def boundary_tangent_normal : Prop := Specs.D04.C12.GreenCirculationAndFlux.boundary_tangent_normalType

def planarRotation : Prop :=
  ∀ ν τ : E 2, ‖ν‖ = 1 → ‖τ‖ = 1 → inner ℝ ν τ = 0 →
    0 < omega 2 ![ν,τ] → τ 0 = -ν 1 ∧ τ 1 = ν 0

/-- At a hole take ρ negative on the hole side. The surrounding domain
is locally on the negative side of -ρ. Compare the two positive unit
tangents using just these local defining functions. -/
def holeOrientation : Prop :=
  ∀ (ρ : E 2 → ℝ) (x τ σ : E 2),
    let ν := normalFromDefining ρ x
    let μ := normalFromDefining (-ρ) x
    μ = -ν ∧ (‖ν‖ = 1 → ‖τ‖ = 1 → ‖σ‖ = 1 →
      inner ℝ ν τ = 0 → inner ℝ μ σ = 0 →
      0 < omega 2 ![ν,τ] → 0 < omega 2 ![μ,σ] → σ = -τ)

end Specs.FourVolumeAnalysis.AN02.BoundarySigns
