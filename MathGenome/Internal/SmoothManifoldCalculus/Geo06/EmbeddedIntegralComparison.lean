import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EmbeddedIntegralComparison
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OutwardFirstOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.EmbeddedCompatibility

/-! The intrinsic operators and the D04 embedded constructions have the same
coefficients and signed integrals on the induced smooth structure. -/

set_option autoImplicit false
noncomputable section

namespace Geo06.EmbeddedIntegralComparison

open Specs.Geo06.EmbeddedIntegralComparison
open SmoothManifolds
open SmoothManifolds.EmbeddedCompatibilityResults
  (intrinsicExteriorDerivative_transport)
open SmoothManifolds.EmbeddedCalculusData (transportField)
open Specs.D04.C01.EuclideanInterfaces.Model (standardBasis)
open Specs.D04.C13.NormalizedFormsAndWedge.Model (coefficient indexTuple)
open Specs.D04.C15.IntrinsicExteriorDerivative.Model (IntrinsicContinuous chartPullback)

universe u v

theorem induced_structure_exists : induced_structure_existsType :=
  EmbeddedCompatibilityResults.induced_structure_exists

theorem induced_euclidean_structure_exists : induced_euclidean_structure_existsType :=
  EmbeddedCompatibilityResults.induced_euclidean_structure_exists

theorem common_domain : common_domainType :=
  EmbeddedCompatibilityResults.common_domain

theorem form_evaluation : form_evaluationType.{u, v} :=
  EmbeddedCompatibilityResults.form_evaluation

theorem every_chart_pullback : every_chart_pullbackType :=
  EmbeddedCompatibilityResults.every_chart_pullback

theorem matching_chart_pullback : matching_chart_pullbackType :=
  EmbeddedCompatibilityResults.matching_chart_pullback

theorem boundary_base : boundary_baseType :=
  EmbeddedCompatibilityResults.boundary_base

theorem boundary_zero : boundary_zeroType :=
  EmbeddedCompatibilityResults.boundary_zero

theorem boundary_geometry : boundary_geometryType :=
  EmbeddedCompatibilityResults.boundary_geometry

theorem boundary_restriction : boundary_restrictionType :=
  EmbeddedCompatibilityResults.boundary_restriction

theorem interval_comparison : interval_comparisonType :=
  EmbeddedCompatibilityResults.interval_comparison

theorem exterior_derivative_comparison : exterior_derivative_comparisonType := by
  intro n N a M hM S hS I hI C k ξ hξ
  obtain ⟨η, hη, _⟩ := intrinsicExteriorDerivative_transport hM S hS I hI C k ξ hξ
  have hEq := ExteriorDerivativeResults.derivative_unique C k ξ _ η
    (Geo06.ExteriorDerivative.chart_formula C k ξ hξ) hη.2.1
  rw [hEq]
  exact hη.2.2

theorem compact_top_form_lift : compact_top_form_liftType := by
  intro n N a M hM S hS I hI η hη hCompact
  have hEmbedded : IntrinsicContinuous η := by
    intro c J
    have hIndex : (fun j => indexTuple J j) = id := (indexTuple J).strictMono.eq_id
    apply continuousOn_iff_continuous_domRestrict.mpr
    refine (hη c).congr (fun u => ?_)
    change _ = coefficient (standardBasis n) (chartPullback c η u) J
    simp only [coefficient, congrFun hIndex, id_eq, chartPullback, dite_eq_left u.property]
    rfl
  have hBij := EmbeddedCompatibilityResults.transportField_bijective S I n
  obtain ⟨ξ, hξ⟩ := hBij.surjective η
  obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent S
  rw [← hξ] at hEmbedded
  have hCont := (Geo06.OrientedIntegration.continuous_top_form_iff C ξ).mpr
    ((EmbeddedCompatibilityResults.continuous_transport hM S hS I hI C n ξ).mpr hEmbedded)
  have hSupport : IsCompact (ModelData.sectionSupport ξ) := by
    rw [← EmbeddedCompatibilityResults.support_identification S I n ξ, hξ]
    exact hCompact
  refine ⟨⟨ξ, hCont, hSupport⟩, hξ, ?_⟩
  rintro ⟨ζ, _, _⟩ hζ
  have hEq : ζ = ξ := hBij.injective (hζ.trans hξ.symm)
  subst ζ
  rfl

theorem integral_comparison : integral_comparisonType := by
  intro n N a M hM S hS I hI o
  obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent S
  obtain ⟨O, hO, hIntegral⟩ := EmbeddedIntegrationResults.integral_comparison hM S hS I hI C o
  exact ⟨O, hO, hIntegral _ (Geo06.OrientedIntegration.integral_spec o)⟩

set_option maxHeartbeats 1200000 in
theorem stokes_specialization : stokes_specializationType := by
  intro d N a M hM S hS I hI C o
  obtain ⟨⟨B, _, _, hB⟩, hOrient⟩ := Geo06.OutwardFirstOrientation.boundary_orientation S o
  obtain ⟨q, ⟨hq, _⟩, _⟩ := hOrient B hB
  obtain ⟨A⟩ := Geo06.CotangentBundles.exists_cotangent B
  refine ⟨B, q, hB, hq, ?_⟩
  intro ξ hξ hc
  obtain ⟨hb, L, K, η, β, hL, hK, hd, hs, hp, hTransport, hRestriction, hValue, hOrientation⟩ :=
    EmbeddedIntegrationResults.stokes_specialization hM S hS I hI C B A hB o q hq
      (Geo06.OrientedIntegration.integral o) (Geo06.OrientedIntegration.integral q)
      (Geo06.OrientedIntegration.integral_spec o) (Geo06.OrientedIntegration.integral_spec q)
      ξ hξ hc
  have hDerivative := ExteriorDerivativeResults.derivative_unique C d ξ η.field _
    hd (Geo06.ExteriorDerivative.chart_formula C d ξ hξ)
  exact ⟨hb, L, K, η, β, hL, hK, hDerivative, hs, hp, hTransport, hRestriction, hValue, hOrientation⟩

end Geo06.EmbeddedIntegralComparison
