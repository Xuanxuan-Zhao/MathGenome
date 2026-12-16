import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Windows
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ClassicalOrbits

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.Classical.WindowsSpec

open OrdinaryV89

/-- The four tests equivalent to mixed affine cancellation in Theorem 7.4. -/
def windowsAndWordsStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → (Multiplicative b ∨ ZeroOnPositive b) →
    (E b ↔ WindowsSpec.MixedWindowCancellation b) ∧
    (E b ↔ BalancedLogCancellation b) ∧
    (E b ↔ N b) ∧
    (E b ↔ WordCancellation b)

/-- The affine tests for a zero target, allowing a zero distinguished factor in the
family itself. All other factors may be arbitrary in this case. -/
def zeroAffineTestsStatement : Prop :=
  ∀ b : ArithmeticSequence, ZeroOnPositive b →
    ∀ (k : ℕ) (L : Fin k → AffineForm) (f : Fin k → ArithmeticSequence)
      (i : Fin k), f i = b →
      let B : ArithmeticSequence := fun n => affineProduct L f (n : ℤ)
      Tendsto (fun X : ℝ => prefixAverage X B) atTop (𝓝 0) ∧
        UniformLogConvergence B 0 ∧ WordCancellation B

/-- The constant is uniform in the sequence and the positive word length. -/
def logarithmicCubeBoundStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ K : ℝ, 0 < K ∧
    ∀ b : ArithmeticSequence, OneBounded b → BalancedLogCancellation b →
      ∀ m : ℕ, 0 < m →
        limsup (Q s m b) atTop ≤ K * (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹)

universe u

/-- Each ordinary Chowla test can independently be replaced by its window test. -/
def classicalEquivalencesStatement : Prop :=
  (O.{u} moebius ↔ O.{u} liouville) ∧
  (O.{u} liouville ↔ U liouville) ∧
  (U liouville ↔ WindowsSpec.Chowla liouville) ∧
  (WindowsSpec.Chowla liouville ↔ WindowsSpec.Chowla moebius) ∧
  (WindowsSpec.Chowla liouville ↔ WindowsSpec.WindowChowla liouville) ∧
  (WindowsSpec.Chowla moebius ↔ WindowsSpec.WindowChowla moebius)

/-- The Liouville formula over positive square divisors. -/
def liouvilleSquareDivisorsStatement : Prop :=
  ∀ n : ℕ, 0 < n →
    liouville n = ∑ d ∈ ApSieveSpec.squareDivisors n, moebius (n / d ^ 2)

/-- The Möbius formula over positive square divisors. -/
def moebiusSquareDivisorsStatement : Prop :=
  ∀ n : ℕ, 0 < n →
    moebius n = ∑ d ∈ ApSieveSpec.squareDivisors n, moebius d * liouville (n / d ^ 2)

end ShiftLimits.Classical.WindowsSpec
