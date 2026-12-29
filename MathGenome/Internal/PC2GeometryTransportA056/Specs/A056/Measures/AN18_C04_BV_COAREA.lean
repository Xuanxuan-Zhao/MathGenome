import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData

open MeasureTheory
open scoped ENNReal
namespace A056

def bvCoareaSpec : Prop :=
  ∀ {n : ℕ} {Ω : Set (E n)} {u : E n → ℝ}, IsOpen Ω → IsBVLoc Ω u →
    ∃ G : Set ℝ, MeasurableSet G ∧ (∀ᵐ t : ℝ ∂volume, t ∈ G) ∧
    ∃ P : ℝ → Measure Ω,
      (∀ t ∈ G, HasLocallyFinitePerimeter Ω (superlevel Ω u t) ∧
        IsPerimeterMeasure (superlevel Ω u t) (P t)) ∧
      (∀ t ∉ G, P t = 0) ∧
      ∀ A : Set Ω, MeasurableSet A → Measurable (fun t => P t A) ∧
        ∀ D, RepresentsGradient Ω u D → D.variation A = ∫⁻ t : ℝ, P t A

end A056
