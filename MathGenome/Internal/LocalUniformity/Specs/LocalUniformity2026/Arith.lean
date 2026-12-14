import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base

namespace LocalUniformity.ArithSpec

def multiplicativeAtOneStatement : Prop :=
  ∀ (f : ArithmeticSequence), CoprimeMultiplicative f →
    (∃ n : ℕ, 0 < n ∧ f n ≠ 0) → f 1 = 1

def liouvilleCompletelyMultiplicativeStatement : Prop :=
  CompletelyMultiplicative liouville

def liouvilleOneStatement : Prop :=
  liouville 1 = 1

def liouvillePrimeStatement : Prop :=
  ∀ p : ℕ, p.Prime → liouville p = -1

def liouvillePrimePowStatement : Prop :=
  ∀ p : ℕ, p.Prime → ∀ a : ℕ, liouville (p ^ a) = (-1 : ℂ) ^ a

def liouvilleOneBoundedStatement : Prop :=
  OneBounded liouville

def liouvilleSqStatement : Prop :=
  ∀ n : ℕ, 0 < n → liouville n ^ 2 = 1

def liouvillePowStatement : Prop :=
  ∀ n : ℕ, 0 < n → ∀ e : ℕ, liouville n ^ e = if Odd e then liouville n else 1

def moebiusMultiplicativeStatement : Prop :=
  CoprimeMultiplicative moebius

def moebiusOneStatement : Prop :=
  moebius 1 = 1

def moebiusPrimeStatement : Prop :=
  ∀ p : ℕ, p.Prime → moebius p = -1

def moebiusPrimePowStatement : Prop :=
  ∀ p : ℕ, p.Prime → ∀ a : ℕ, 2 ≤ a → moebius (p ^ a) = 0

def moebiusOneBoundedStatement : Prop :=
  OneBounded moebius

def moebiusSqStatement : Prop :=
  ∀ n : ℕ, 0 < n → moebius n ^ 2 = if Squarefree n then (1 : ℂ) else 0

def moebiusEqSqMulLiouvilleStatement : Prop :=
  ∀ n : ℕ, 0 < n → moebius n = moebius n ^ 2 * liouville n

def moebiusPowStatement : Prop :=
  ∀ n : ℕ, 0 < n → ∀ e : ℕ, 0 < e → moebius n ^ e = moebius n ^ 2 * liouville n ^ e

end LocalUniformity.ArithSpec
