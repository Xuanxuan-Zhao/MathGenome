import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DTwoScaleData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePublic

namespace ArithmeticShiftLaws.D10JointSpec

open Filter MeasureTheory
open OrdinaryV89 (K)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffinePublicSpec (Prediction)
open OrdinaryV89.AffineRecords (Factors)
open DTwoScaleDataSpec
open scoped Topology

/-- Expected row error of the common word in a specified prime family. -/
noncomputable def expectedRowError {k : ℕ} {v : Factors k} {A : Model v}
    {d₀ P J : ℕ+} {B : ℕ} (e : K ≃ᵐ Circle) (D : Prediction A d₀ B P J)
    (V : Finset Nat.Primes) : ℝ :=
  ∫ x, primeMean ℝ V (fun p =>
    rowMean ℝ P J p (A.prefixModel.z x.1) (discrepancy e D.vector x))
    ∂law A P D.auxiliaryLaw

/-- Joint prediction at the two prime scales. Both errors use the same vector decoder,
message and sample law. The conditional phase law in the prediction context is
given the background alone. -/
def jointPredictionStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (d₀ : ℕ+) (B : ℕ),
    AdmissibleB B →
    ∃ (P J : ℕ → ℕ+) (D : ∀ n, Prediction A d₀ B (P n) (J n)) (M : ℕ → ℕ+),
      Successful e (fun n => (D n).vector) M ∧
      Tendsto (fun n => expectedRowError e (D n) (largePrimes (P n))) atTop (𝓝 0) ∧
      Tendsto (fun n => expectedRowError e (D n) (smallPrimes B (P n))) atTop (𝓝 0)

end ArithmeticShiftLaws.D10JointSpec
