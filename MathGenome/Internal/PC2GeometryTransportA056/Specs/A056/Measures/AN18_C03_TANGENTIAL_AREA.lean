import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SurfaceCoareaChart

open MeasureTheory
open scoped ENNReal
namespace A056.TangentialAreaSpec

def statement : Prop :=
  ∀ {m n q : ℕ}, 1 ≤ m → m ≤ n → ∀ {S U : Set (E n)} {f : E n → E q},
    NullMeasurableSet S (H m) → CountablyRectifiable m S →
    IsLocallyFiniteMeasure ((H m).restrict S) →
    IsOpen U → S ⊆ U → LocallyLipschitzOn U f →
    ∃ (T : E n → G n m) (D : E n → E n →L[ℝ] E q), Measurable T ∧ Measurable D ∧
      (∀ᵐ x ∂(H m).restrict S, HasApproxTangent S x (T x) ∧
        (∀ Q : G n m, HasApproxTangent S x Q → Q = T x) ∧
        (D x).comp (T x).val = D x ∧
        (DifferentiableAt ℝ f x → D x = (fderiv ℝ f x).comp (T x).val)) ∧
      SurfaceAreaSpec.onCharts S f T D ∧
      (m ≤ q → AEMeasurable (SurfaceAreaSpec.jac T D) ((H m).restrict S) ∧
        ∀ {g : E n → ℝ≥0∞}, AEMeasurable g ((H m).restrict S) →
          AEMeasurable (weightedMultiplicity S f g) (H m) ∧
          (∫⁻ x in S, g x * SurfaceAreaSpec.jac T D x ∂H m) =
            ∫⁻ y, weightedMultiplicity S f g y ∂H m) ∧
      (1 ≤ q → q ≤ m →
        (∀ {g : E n → ℝ≥0∞}, AEMeasurable g ((H m).restrict S) →
          AEMeasurable (sliceLIntegral (↑(m-q) : ℝ) S f g) (euclideanVolume q) ∧
          (∫⁻ x in S, g x * ENNReal.ofReal (rowJacobian ((D x).comp
            (planeSubspace (T x)).subtypeL)) ∂H m) =
            ∫⁻ y, sliceLIntegral (↑(m-q) : ℝ) S f g y ∂euclideanVolume q) ∧
        ∀ᵐ y ∂euclideanVolume q,
          let R := fiber S f y
          let d := m-q
          NullMeasurableSet R (H d) ∧ CountablyRectifiable d R ∧
          ∀ᵐ x ∂(H d).restrict R, ∃ P : G n d, HasApproxTangent R x P ∧
            planeSubspace P = planeSubspace (T x) ⊓ (D x).ker)

end A056.TangentialAreaSpec
