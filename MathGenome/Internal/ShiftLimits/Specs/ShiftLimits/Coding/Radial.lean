import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRadialLoss

open scoped BigOperators Topology
open Filter OrdinaryV89

namespace ShiftLimits.Coding.RadialSpec

/-- For each finite prime set, the exact-once divisibility majorant bounds
the modulus on positive integers and has the stated period. -/
def majorantBoundPeriodic : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∀ n : ℕ, 0 < n → ‖b n‖ ≤ radialMajorant b S n) ∧
      Function.Periodic (radialMajorant b S) (∏ p ∈ S, p ^ 2)

/-- The Euler product gives both the one-period mean and the ordinary mean. -/
def periodicMean : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      let M := ∏ p ∈ S, p ^ 2
      radialPrefixAverage (radialMajorant b S) M = radialMean b S ∧
      Tendsto (radialPrefixAverage (radialMajorant b S)) atTop (𝓝 (radialMean b S))

/-- The means of the truncated majorants vanish when the defect series diverges. -/
def meanVanishes : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → ¬ Summable (radialPrimeLoss b) →
    Tendsto (fun B : ℕ => radialMean b ((Finset.range B).filter Nat.Prime)) atTop (𝓝 0)

/-- Divergent prime defect implies ordinary mean zero for the modulus. -/
def absoluteMean : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    ¬ Summable (radialPrimeLoss b) →
    Tendsto (radialPrefixAverage (fun n => ‖b n‖)) atTop (𝓝 0)

/-- The same absolute cancellation holds on every positive-slope affine form. -/
def affineAbsoluteMean : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    ¬ Summable (radialPrimeLoss b) → ∀ L : AffineForm,
    Tendsto (radialPrefixAverage (fun n => ‖zeroExtend b (L.eval n)‖)) atTop (𝓝 0)

/-- A divergent prime defect in any slot suffices for the weighted product.
The boundedness of the weight alone suffices for this conclusion. -/
def weightedAffineCancellation : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ArithmeticSequence) (j : Fin k),
    (∀ i, OneBounded (f i)) → Multiplicative (f j) → ¬ Summable (radialPrimeLoss (f j)) →
    ∀ (ψ : ArithmeticSequence) (C : ℝ), 0 ≤ C → (∀ n : ℕ, 0 < n → ‖ψ n‖ ≤ C) →
      Tendsto (fun X : ℝ => positiveAffinePrefixAverage X L f ψ) atTop (𝓝 (0 : ℂ))

/-- The divergent case of the weighted affine conclusion `(Eₖ)`. -/
def boundedPeriodicAffineCancellation : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ArithmeticSequence) (j : Fin k),
    (∀ i, OneBounded (f i)) → Multiplicative (f j) → ¬ Summable (radialPrimeLoss (f j)) →
    WeightedAffineCancellation L f

end ShiftLimits.Coding.RadialSpec
