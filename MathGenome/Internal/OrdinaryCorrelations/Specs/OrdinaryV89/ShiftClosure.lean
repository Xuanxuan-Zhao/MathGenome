import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrbitDefs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Set
open scoped Topology ENat

namespace OrdinaryV89.ShiftClosure

noncomputable section

/-- A one-sided word in the closed complex unit disk. -/
abbrev Word := ℕ → K

/-- The left shift, with the first letter indexed by zero. -/
def leftShift (x : Word) : Word := fun j => x (j + 1)

/-- The weighted product distance used for one-sided words. -/
def wordDistance (x y : Word) : ℝ :=
  ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * ‖(x j : ℂ) - (y j : ℂ)‖

/-- A finite sup-norm cover of the length-`n` initial words, using closed balls. -/
def PrefixCover (S : Set Word) (r : ℝ) (n : ℕ)
    (C : Finset (Fin n → ℂ)) : Prop :=
  ∀ x ∈ S, ∃ c ∈ C, ∀ j : Fin n, ‖(x j : ℂ) - c j‖ ≤ r

/-- At each positive accuracy the length-`n` covering numbers are subexponential. -/
def HasSubexponentialPrefixCovers (S : Set Word) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ C : Finset (Fin n → ℂ), PrefixCover S r n C ∧ (C.card : ℝ) ≤ Real.exp (ε * n)

/-- The closure in the product topology, which is induced by `wordDistance`. -/
abbrev ClosedWords (S : Set Word) := ↥(closure S)

namespace Spec

def wordType := Type
def leftShiftType := Word → Word
def wordDistanceType := Word → Word → ℝ
def prefixCoverType := (S : Set Word) → ℝ → (n : ℕ) → Finset (Fin n → ℂ) → Prop
def hasSubexponentialPrefixCoversType := Set Word → Prop
def closedWordsType := Set Word → Type

/-- The compact system obtained by closing a shift-stable family of words. -/
def zeroEntropyStatement : Prop :=
  ∃ m : MetricSpace Word,
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Word) ∧
    (∀ x y : Word, @dist Word m.toDist x y = wordDistance x y) ∧
    letI : MetricSpace Word := m
    ∀ S : Set Word, S.Nonempty → MapsTo leftShift S S → HasSubexponentialPrefixCovers S →
      let Y := ClosedWords S
      Nonempty Y ∧ CompactSpace Y ∧
      ∃ T : Y → Y, (∀ x : Y, leftShift x.val = (T x).val) ∧
        Continuous T ∧ LocalUniformity.HasZeroOrbitBallEntropy T ∧
        Continuous (fun x : Y => (x.val 0 : ℂ))

end Spec

end
end OrdinaryV89.ShiftClosure
