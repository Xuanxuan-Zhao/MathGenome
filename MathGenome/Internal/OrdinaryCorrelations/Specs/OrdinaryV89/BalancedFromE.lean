import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89

/-- Cancellation for all distinct signed shifts, with the left block using
(b) and the equally large right block using its complex conjugate. -/
def BalancedCorrelations (b : ArithmeticSequence) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ h : Fin m ⊕ Fin m → ℤ, Function.Injective h →
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n =>
      (∏ i : Fin m, zeroExtend b ((n : ℤ) + h (.inl i))) *
      (∏ i : Fin m, star (zeroExtend b ((n : ℤ) + h (.inr i))))))
      atTop (𝓝 (0 : ℂ))

/-- Cancellation of the unconjugated shift products at each positive even order. -/
def EvenOrderCorrelations (b : ArithmeticSequence) : Prop :=
  ∀ (k : ℕ), 0 < k → Even k → ∀ h : Fin k → ℤ, Function.Injective h →
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n =>
      ∏ i : Fin k, zeroExtend b ((n : ℤ) + h i))) atTop (𝓝 (0 : ℂ))

namespace BalancedFromESpec

def balancedCorrelationsType := ArithmeticSequence → Prop
def evenOrderCorrelationsType := ArithmeticSequence → Prop

def balancedOfEStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b → E b → BalancedCorrelations b

def cubeOfBalancedStatement : Prop :=
  ∀ b : ArithmeticSequence, BalancedCorrelations b → B b

def cubeOfEStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b → E b → B b

def balancedIffEvenOrderOfRealStatement : Prop :=
  ∀ b : ArithmeticSequence, (∀ n : ℕ, 0 < n → (b n).im = 0) →
    (BalancedCorrelations b ↔ EvenOrderCorrelations b)

end BalancedFromESpec

end OrdinaryV89
