import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ChartDifferential
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C02_AREA

open MeasureTheory Function
open scoped NNReal ENNReal
namespace A056.SurfaceAreaSpec

/-- The chart clause of ChartDifferentialSpec.chartDifferential. -/
def onCharts {m n q : ℕ} (S : Set (E n)) (f : E n → E q)
    (T : E n → G n m) (D : E n → E n →L[ℝ] E q) : Prop :=
      ∀ {A : Set (E m)} {p : E m → E n} {L M : ℝ≥0},
        Set.MapsTo p A S → LipschitzOnWith L p A →
        (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M * dist (p x) (p y)) →
        ∀ᵐ a ∂volume, a ∈ A →
          DifferentiableWithinAt ℝ p A a ∧ DifferentiableWithinAt ℝ (f ∘ p) A a ∧
          ∀ (B : E m →L[ℝ] E n) (C : E m →L[ℝ] E q),
            HasFDerivWithinAt p B A a → HasFDerivWithinAt (f ∘ p) C A a →
            Injective B ∧ B.range = planeSubspace (T (p a)) ∧ (D (p a)).comp B = C

noncomputable def jac {m n q : ℕ} (T : E n → G n m)
    (D : E n → E n →L[ℝ] E q) (x : E n) : ℝ≥0∞ :=
  ENNReal.ofReal (columnJacobian ((D x).comp (planeSubspace (T x)).subtypeL))

def nullImage : Prop :=
  ∀ {m n q : ℕ} {U N : Set (E n)} {f : E n → E q},
    LocallyLipschitzOn U f → N ⊆ U → H m N = 0 → H m (f '' N) = 0

def area : Prop :=
  ∀ {m n q : ℕ}, 1 ≤ m → m ≤ n → m ≤ q → ∀ {S U : Set (E n)} {f : E n → E q},
    NullMeasurableSet S (H m) → CountablyRectifiable m S →
    IsLocallyFiniteMeasure ((H m).restrict S) →
    IsOpen U → S ⊆ U → LocallyLipschitzOn U f →
    ∀ {T : E n → G n m} {D : E n → E n →L[ℝ] E q}, onCharts S f T D →
    AEMeasurable (jac T D) ((H m).restrict S) ∧
    ∀ {g : E n → ℝ≥0∞}, AEMeasurable g ((H m).restrict S) →
      AEMeasurable (weightedMultiplicity S f g) (H m) ∧
      (∫⁻ x in S, g x * jac T D x ∂H m) = ∫⁻ y, weightedMultiplicity S f g y ∂H m

def imageTangent : Prop :=
  ∀ {m n q : ℕ}, 1 ≤ m → m ≤ n → m ≤ q → ∀ {S R : Set (E n)} {f : E n → E q},
    CountablyRectifiable m S → IsLocallyFiniteMeasure ((H m).restrict S) →
    ∀ {T : E n → G n m} {D : E n → E n →L[ℝ] E q}, onCharts S f T D →
    R ⊆ S → NullMeasurableSet R (H m) → ∀ {L M : ℝ≥0}, LipschitzOnWith L f R →
    (∀ x ∈ R, ∀ y ∈ R, dist x y ≤ M * dist (f x) (f y)) →
    ∀ᵐ x ∂(H m).restrict R, ∃ Q : G q m, HasApproxTangent (f '' R) (f x) Q ∧
      planeSubspace Q = (planeSubspace (T x)).map (D x).toLinearMap

end A056.SurfaceAreaSpec
