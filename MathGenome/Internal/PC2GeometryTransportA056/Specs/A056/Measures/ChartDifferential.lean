import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C03_FLAT_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.JacobianData
import Mathlib.Analysis.Calculus.FDeriv.Basic

open MeasureTheory Filter Metric Function
open scoped NNReal Topology

namespace A056.ChartDifferentialSpec

def densityDirections : Prop :=
  ∀ {m : ℕ} {A : Set (E m)} {a : E m},
    Tendsto (fun r => volume (A ∩ closedBall a r) / volume (closedBall a r))
      (𝓝[>] 0) (𝓝 1) →
    tangentConeAt ℝ A a = Set.univ ∧
    ∀ {q : ℕ} {p : E m → E q} {B C : E m →L[ℝ] E q},
      HasFDerivWithinAt p B A a → HasFDerivWithinAt p C A a → B = C

def transition : Prop :=
  ∀ {m : ℕ} {A : Set (E m)} {a : E m} {p : E m → E m} {B : E m →L[ℝ] E m}
    {L : ℝ≥0}, a ∈ A → tangentConeAt ℝ A a = Set.univ →
    (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ L * dist (p x) (p y)) →
    HasFDerivWithinAt p B A a → Bijective B

/-- The second field is the extension by zero normal to the first field.
Within derivatives cover every differentiable ambient extension of either restriction. -/
def chartDifferential : Prop :=
  ∀ {m n q : ℕ}, 1 ≤ m → m ≤ n → ∀ {S U : Set (E n)} {f : E n → E q},
    NullMeasurableSet S (H m) → CountablyRectifiable m S →
    IsLocallyFiniteMeasure ((H m).restrict S) →
    IsOpen U → S ⊆ U → LocallyLipschitzOn U f →
    ∃ (T : E n → G n m) (D : E n → E n →L[ℝ] E q), Measurable T ∧ Measurable D ∧
      (∀ᵐ x ∂(H m).restrict S, HasApproxTangent S x (T x) ∧
        (∀ Q : G n m, HasApproxTangent S x Q → Q = T x) ∧
        (D x).comp (T x).val = D x ∧
        (DifferentiableAt ℝ f x → D x = (fderiv ℝ f x).comp (T x).val)) ∧
      ∀ {A : Set (E m)} {p : E m → E n} {L M : ℝ≥0},
        Set.MapsTo p A S → LipschitzOnWith L p A →
        (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M * dist (p x) (p y)) →
        ∀ᵐ a ∂volume, a ∈ A →
          DifferentiableWithinAt ℝ p A a ∧ DifferentiableWithinAt ℝ (f ∘ p) A a ∧
          ∀ (B : E m →L[ℝ] E n) (C : E m →L[ℝ] E q),
            HasFDerivWithinAt p B A a → HasFDerivWithinAt (f ∘ p) C A a →
            Injective B ∧ B.range = planeSubspace (T (p a)) ∧ (D (p a)).comp B = C

end A056.ChartDifferentialSpec
