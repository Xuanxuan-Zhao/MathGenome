import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BalancedLog
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrdinaryCycle

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.WindowsSpec

/-- The moving logarithmic test of all products from (E). -/
def MixedWindowCancellation (b : ArithmeticSequence) : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ F : MixedAffineFamily b k,
    UniformLogConvergence (fun n => affineProduct F.forms F.factors (n : ℤ)) 0

noncomputable section

/-- The shift products used in the classical tests, with the signed-shift convention. -/
def chowlaProduct (b : ArithmeticSequence) {k : ℕ}
    (h : Fin k → ℤ) (e : Fin k → ℕ) : ArithmeticSequence :=
  fun n => ∏ i, (zeroExtend b ((n : ℤ) + h i)) ^ e i

/-- Ordinary Chowla cancellation for exponents one or two, with a first power. -/
def Chowla (b : ArithmeticSequence) : Prop :=
  ∀ (k : ℕ) (h : Fin k → ℤ) (e : Fin k → ℕ), Function.Injective h →
    (∀ i, e i = 1 ∨ e i = 2) → (∃ i, e i = 1) →
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (chowlaProduct b h e)) atTop (𝓝 0)

/-- The same Chowla products tested in moving logarithmic windows. -/
def WindowChowla (b : ArithmeticSequence) : Prop :=
  ∀ (k : ℕ) (h : Fin k → ℤ) (e : Fin k → ℕ), Function.Injective h →
    (∀ i, e i = 1 ∨ e i = 2) → (∃ i, e i = 1) →
    UniformLogConvergence (chowlaProduct b h e) 0

universe u

/-- The window and word-family equivalences of Theorem 1.9. -/
def windowsAndWordsStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    (E b ↔ MixedWindowCancellation b) ∧
    (E b ↔ BalancedLogCancellation b) ∧
    (E b ↔ N b) ∧ (E b ↔ WordCancellation b)

/-- The classical equivalences of Theorem 1.9, including both independent
replacements of an ordinary Chowla test by its moving-window version. -/
def classicalEquivalencesStatement : Prop :=
  (O.{u} moebius ↔ O.{u} liouville) ∧
  (O.{u} liouville ↔ U liouville) ∧
  (U liouville ↔ Chowla liouville) ∧
  (Chowla liouville ↔ Chowla moebius) ∧
  (Chowla liouville ↔ WindowChowla liouville) ∧
  (Chowla moebius ↔ WindowChowla moebius)

end
end OrdinaryV89.WindowsSpec
