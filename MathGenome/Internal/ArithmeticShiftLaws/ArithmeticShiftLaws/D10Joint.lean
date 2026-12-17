import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.D10Joint
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.JointPrediction
import Batteries.Tactic.OpenPrivate

namespace ArithmeticShiftLaws.D10Joint

open OrdinaryV89 (K)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffinePublicSpec (Prediction)
open OrdinaryV89.AffineRecords (Factors)
open D10JointSpec (expectedRowError)
open DTwoScaleDataSpec

open private prime_rows_nonneg from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePublic

private theorem expectedRowError_nonneg {k : ℕ} {v : Factors k} {A : Model v}
    {d₀ P J : ℕ+} {B : ℕ} (e : K ≃ᵐ Circle) (D : Prediction A d₀ B P J)
    (V : Finset Nat.Primes) : 0 ≤ expectedRowError e D V :=
  prime_rows_nonneg (law A P D.auxiliaryLaw) (fun x => A.prefixModel.z x.1)
    P J V (discrepancy e D.vector) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem jointPrediction : D10JointSpec.jointPredictionStatement := by
  intro k v e A d₀ B hB
  obtain ⟨P, J, D, M, hsuccess⟩ :=
    ComplexShiftLimits.Companion.JointPrediction.jointPrediction e A d₀ B hB
  have hsum := hsuccess.2.2.2.2.2
  have hlarge (n : ℕ) := expectedRowError_nonneg e (D n) (largePrimes (P n))
  have hsmall (n : ℕ) := expectedRowError_nonneg e (D n) (smallPrimes B (P n))
  refine ⟨P, J, D, M, hsuccess, ?_, ?_⟩
  · exact squeeze_zero hlarge (fun n => le_add_of_nonneg_right (hsmall n)) hsum
  · exact squeeze_zero hsmall (fun n => le_add_of_nonneg_left (hlarge n)) hsum

end ArithmeticShiftLaws.D10Joint
