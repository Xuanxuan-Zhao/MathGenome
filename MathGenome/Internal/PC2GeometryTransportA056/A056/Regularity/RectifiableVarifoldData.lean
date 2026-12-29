import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiableVarifoldData

noncomputable section
namespace A056.RectifiableVarifoldData
open A056.RectifiableVarifoldDataSpec
abbrev surfaceMeasure : surfaceMeasureType := @A056.surfaceMeasure
abbrev surfaceWeight : surfaceWeightType := @A056.surfaceWeight
abbrev tangentGraphMeasure : tangentGraphMeasureType := @A056.tangentGraphMeasure
abbrev IsRectifiablePresentation : IsRectifiablePresentationType := @A056.IsRectifiablePresentation
abbrev Represents : RepresentsType := @A056.Varifold.Represents
abbrev IsRectifiable : IsRectifiableType := @A056.Varifold.IsRectifiable
abbrev IsIntegral : IsIntegralType := @A056.Varifold.IsIntegral
end A056.RectifiableVarifoldData

open MeasureTheory
open scoped ENNReal
namespace A056

variable {N m : ℕ} {U M : Set (E N)} {θ : U → ℝ} {T : E N → G N m}

theorem IsRectifiablePresentation.graph_aemeasurable
    (h : IsRectifiablePresentation M θ T) :
    AEMeasurable (fun x : U => (x, T x.val)) (surfaceWeight m M θ) := by
  exact (measurable_id.aemeasurable.prodMk h.2.2.2.2.1).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem IsRectifiablePresentation.lintegral_graph
    (h : IsRectifiablePresentation M θ T)
    {φ : GrassmannBundle U m → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ z ∂tangentGraphMeasure M θ T =
      ∫⁻ x, ENNReal.ofReal (θ x) * φ (x, T x.val) ∂surfaceMeasure U m M := by
  rw [tangentGraphMeasure, lintegral_map' hφ.aemeasurable h.graph_aemeasurable]
  exact lintegral_withDensity_eq_lintegral_mul₀' h.2.2.2.2.2.1.ennreal_ofReal
    (hφ.comp_aemeasurable h.graph_aemeasurable)

theorem Varifold.Represents.weight_eq {V : Varifold U m} (h : V.Represents M θ T) :
    V.weight = surfaceWeight m M θ := by
  rw [Varifold.weight, h.2, tangentGraphMeasure,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h.1.graph_aemeasurable]
  exact Measure.map_id

end A056
