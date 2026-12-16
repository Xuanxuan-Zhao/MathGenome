import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.GrowingTests
import Mathlib.GroupTheory.QuotientGroup.Basic

open MeasureTheory Filter
open scoped ENNReal Nat

namespace ShiftLimits.QuotientWordSpec

open GrowingTestsSpec

noncomputable section

variable {G : Type*} [CommGroup G]

abbrev QuotientAlphabet (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G) :=
  G ⧸ multiplicativityDefect q P

def quotientLetter (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G) (n : ℕ) :
    QuotientAlphabet q P :=
  QuotientGroup.mk' _ (residueMultiplicative q P n)

def strippedPart (q : ℕ+) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ (q : ℕ)), p ^ n.factorization p

def quotientRevealModulus (q : ℕ+) (b : ℕ) : ℕ :=
  (q : ℕ) * ∏ p ∈ (q : ℕ).primeFactors, p ^ b

def quotientExceptional (q : ℕ+) (b m : ℕ) : Set ℕ :=
  {n | ∃ i : Fin m, ∃ p ∈ (q : ℕ).primeFactors, p ^ b ∣ n + (i : ℕ)}

def quotientRevealExponent (D : ℝ) (N : ℕ+) : ℕ :=
  ⌈(2 * D + 4) * Real.logb 2 (logSampleSize N)⌉₊

/-- Expected payload length when each exceptional letter is sent in a fixed-width binary code. -/
def quotientExceptionalCost [Finite G] (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G)
    (N : ℕ+) (b m : ℕ) : ℝ :=
  ((ProcessSpec.uniformPrefix N : Measure ℕ) (quotientExceptional q b m)).toReal *
    (m * (⌈Real.logb 2 (Nat.card (QuotientAlphabet q P) : ℝ)⌉₊ : ℝ))

def homomorphicQuotientStatement : Prop :=
  ∀ {G : Type*} [CommGroup G] (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G),
    ∃ χ : (ZMod (q : ℕ))ˣ →* QuotientAlphabet q P,
      ∀ u, χ u = QuotientGroup.mk' (multiplicativityDefect q P) (P u)

def homomorphicQuotientMinimalStatement : Prop :=
  ∀ {G H : Type*} [CommGroup G] [Group H] (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G)
    (f : G →* H),
    multiplicativityDefect q P ≤ f.ker ↔
      ∃ χ : (ZMod (q : ℕ))ˣ →* H, ∀ u, χ u = f (P u)

def quotientLetterStrippedStatement : Prop :=
  ∀ {G : Type*} [CommGroup G] (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G),
    ∃ (χ : (ZMod (q : ℕ))ˣ →* QuotientAlphabet q P)
      (h : ∀ n : ℕ, 0 < n → (strippedPart q n).Coprime (q : ℕ)),
      (∀ u, χ u = QuotientGroup.mk' (multiplicativityDefect q P) (P u)) ∧
      ∀ n : ℕ, (hn : 0 < n) →
        quotientLetter q P n = χ (ZMod.unitOfCoprime (strippedPart q n) (h n hn))

def quotientWordDecodeStatement : Prop :=
  ∀ {G : Type*} [CommGroup G] (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G) (b m : ℕ),
    ∃ decode : ZMod (quotientRevealModulus q b) → (Fin m → QuotientAlphabet q P),
      ∀ n : ℕ, 0 < n → n ∉ quotientExceptional q b m →
        arithmeticWord (quotientLetter q P) m n = decode (n : ZMod (quotientRevealModulus q b))

def quotientExceptionalProbabilityStatement : Prop :=
  ∀ (q : ℕ+) (N : ℕ+) (b m : ℕ),
    ((ProcessSpec.uniformPrefix N : Measure ℕ) (quotientExceptional q b m)).toReal ≤
      ((q : ℕ).primeFactors.card : ℝ) * m * (((2 : ℝ) ^ b)⁻¹ + (N : ℝ)⁻¹)

def quotientWordEntropyBoundStatement : Prop :=
  ∀ {G : Type*} [CommGroup G] [Finite G] (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G)
    (N : ℕ+) (b m : ℕ),
    blockEntropy (quotientLetter q P) N m ≤
      Real.logb 2 (quotientRevealModulus q b : ℝ) + 1 + quotientExceptionalCost q P N b m

def quotientExceptionalCostUniformStatement : Prop :=
  ∀ {G : Type*} [CommGroup G] [Finite G] (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G)
    (D : ℝ), 1 ≤ D → ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ (N : ℕ+), N₀ ≤ (N : ℕ) → ∀ m : ℕ,
        (m : ℝ) ≤ (logSampleSize N) ^ D →
        quotientExceptionalCost q P N (quotientRevealExponent D N) m ≤ ε

def quotientWordEntropyUniformStatement : Prop :=
  ∀ {G : Type*} [CommGroup G] [Finite G] (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G)
    (D : ℝ), 1 ≤ D → ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ (N : ℕ+), N₀ ≤ (N : ℕ) → ∀ m : ℕ,
        (m : ℝ) ≤ (logSampleSize N) ^ D →
        |blockEntropy (quotientLetter q P) N m| ≤ ε * logSampleSize N

set_option linter.checkUnivs false

abbrev quotientLetterType := type_of% @quotientLetter
abbrev strippedPartType := type_of% @strippedPart
abbrev quotientRevealModulusType := type_of% @quotientRevealModulus
abbrev quotientExceptionalType := type_of% @quotientExceptional
abbrev quotientRevealExponentType := type_of% @quotientRevealExponent
abbrev quotientExceptionalCostType := type_of% @quotientExceptionalCost

end

end ShiftLimits.QuotientWordSpec
