import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.AnalyticData

open LocalUniformity

namespace ComplexShiftLimits.Companion.PhaseModelBridgeSpec

open AnalyticDataSpec

/-- Rough primes are coprime to the level, which equals the conductor by primitivity. -/
def roughPrimeCoprimeStatement : Prop :=
  ∀ (X : ℝ) (a : AnalyticDataSpec.ModelPair), ModelSpec.LargeScale X → AdmissiblePair X a →
    ∀ (p : ℕ), p.Prime → roughCutoff X < (p : ℝ) → p.Coprime (a.xi.level : ℕ)

/-- The multiplicative NT-LU model on a phase input is a completely multiplicative phase. -/
def modelPhaseStatement : Prop :=
  ∀ (f : ShiftSpec.Phase) (X : ℝ) (a : AnalyticDataSpec.ModelPair),
    ModelSpec.LargeScale X → AdmissiblePair X a →
    ∃ g : ShiftSpec.Phase, ∀ n : ℕ, 0 < n →
      g.toArithmeticSequence n = model f.toArithmeticSequence X a n

/-- The phase model preserves the input at every small prime power and takes the
corresponding power of the primitive twist at every rough prime power. -/
def modelPrimePowStatement : Prop :=
  ∀ (f : ShiftSpec.Phase) (X : ℝ) (a : AnalyticDataSpec.ModelPair),
    ModelSpec.LargeScale X → AdmissiblePair X a →
    ∀ (p k : ℕ), p.Prime → 0 < k →
      model f.toArithmeticSequence X a (p ^ k) =
        if (p : ℝ) ≤ roughCutoff X then f.toArithmeticSequence (p ^ k)
        else characterTwist a.xi.character a.tau p ^ k

/-- Comparison of the two squared-distance conventions on phase inputs. -/
def roughDistanceStatement : Prop :=
  ∀ (f : ShiftSpec.Phase) (X : ℝ) (a : AnalyticDataSpec.ModelPair),
    ModelSpec.LargeScale X → AdmissiblePair X a →
    roughDistance X f.toArithmeticSequence a =
      2 * LocalUniformity.roughDistanceSq X (roughCutoff X)
        f.toArithmeticSequence a.xi.character a.tau

/-- The same comparison for the two admissible primitive twists used in separation. -/
def roughPairDistanceStatement : Prop :=
  ∀ (X : ℝ) (a b : AnalyticDataSpec.ModelPair), ModelSpec.LargeScale X →
    AdmissiblePair X a → AdmissiblePair X b →
    roughPairDistance X a b =
      2 * LocalUniformity.roughDistanceSq X (roughCutoff X)
        (characterTwist a.xi.character a.tau) b.xi.character b.tau

end ComplexShiftLimits.Companion.PhaseModelBridgeSpec
