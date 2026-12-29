import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CriticalImage

open MeasureTheory
open scoped ENNReal
namespace A056.AreaSpec

def indicator : Prop :=
  ∀ {m n : ℕ} (U S : Set (E m)) (f : E m → E n) (y : E n),
    weightedMultiplicity U f (S.indicator (fun _ => 1)) y =
      ((fiber (U ∩ S) f y).encard : ℝ≥0∞)

def exceptional : Prop := CriticalImageSpec.criticalImage

def area : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → m ≤ n →
  ∀ {U : Set (E m)} {f : E m → E n}, IsOpen U → LocallyLipschitzOn U f →
  ∀ {g : E m → ℝ≥0∞}, AEMeasurable g ((euclideanVolume m).restrict U) →
    AEMeasurable (weightedMultiplicity U f g) (H m) ∧
    (∫⁻ x in U, g x * columnJacobianAtENNReal f x ∂euclideanVolume m) =
      ∫⁻ y, weightedMultiplicity U f g y ∂H m

def signed : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → m ≤ n →
  ∀ {U : Set (E m)} {f : E m → E n}, IsOpen U → LocallyLipschitzOn U f →
  ∀ {g : E m → ℝ}, AEMeasurable g ((euclideanVolume m).restrict U) →
    Integrable (fun x => |g x| * columnJacobianAt f x) ((euclideanVolume m).restrict U) →
    (∀ᵐ y ∂H m, weightedMultiplicity U f (fun x => ENNReal.ofReal |g x|) y < ∞) ∧
    Integrable (signedMultiplicity U f g) (H m) ∧
    (∫ x in U, g x * columnJacobianAt f x ∂euclideanVolume m) =
      ∫ y, signedMultiplicity U f g y ∂H m

end A056.AreaSpec
