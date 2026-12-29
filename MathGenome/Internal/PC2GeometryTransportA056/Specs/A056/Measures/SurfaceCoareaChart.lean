import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SurfaceArea
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.LevelTangent

open MeasureTheory Function Set
open scoped NNReal ENNReal
namespace A056.SurfaceCoareaChartSpec

/-- The fields are the measurable representatives supplied by chartDifferential.
Only the chart restriction of the derivative is used. -/
def chart : Prop :=
  ∀ {m n q : ℕ}, 1 ≤ q → q ≤ m → m ≤ n →
    ∀ {A : Set (E m)} {p : E m → E n} {f : E n → E q} {L M K : ℝ≥0},
    NullMeasurableSet A volume → LipschitzOnWith L p A →
    (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M * dist (p x) (p y)) →
    LipschitzOnWith K f (p '' A) →
    ∀ {T : E n → G n m} {D : E n → E n →L[ℝ] E q},
    Measurable T → Measurable D → SurfaceAreaSpec.onCharts (p '' A) f T D →
    ∀ {g : E n → ℝ≥0∞}, AEMeasurable g ((H m).restrict (p '' A)) →
    let R := p '' A
    let d := m-q
    AEMeasurable (sliceLIntegral d R f g) (euclideanVolume q) ∧
    (∫⁻ x in R, g x * ENNReal.ofReal (rowJacobian ((D x).comp
      (planeSubspace (T x)).subtypeL)) ∂H m) =
      ∫⁻ y, sliceLIntegral d R f g y ∂euclideanVolume q ∧
    ∀ᵐ y ∂euclideanVolume q, let S := fiber R f y
      NullMeasurableSet S (H d) ∧ CountablyRectifiable d S ∧
      IsLocallyFiniteMeasure ((H d).restrict S) ∧
      ∀ᵐ x ∂(H d).restrict S, ∃ P : G n d, HasApproxTangent S x P ∧
        planeSubspace P = planeSubspace (T x) ⊓ (D x).ker

end A056.SurfaceCoareaChartSpec
