import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Compatible
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OrdinaryV89.ApPadicSpec

open LocalUniformity.Compatible

abbrev residueCompatibleStatement := Expected.residueCompatibleStatement
abbrev residueExistsUniqueStatement := Expected.residueExistsUniqueStatement
abbrev integerEmbeddingStatement := Expected.integerEmbeddingStatement
abbrev domainStatement := Expected.domainStatement
abbrev valuationResidueStatement := Expected.valuationResidueStatement
abbrev valuationMulStatement := Expected.valuationMulStatement
abbrev valuationZeroStatement := Expected.valuationZeroStatement
abbrev fractionValuationStatement := Expected.fractionValuationStatement
abbrev haarProbabilityStatement := Expected.haarProbabilityStatement
abbrev haarTranslationStatement := Expected.haarTranslationStatement
abbrev cylinderMassStatement := Expected.cylinderMassStatement
abbrev haarUniqueStatement := Expected.haarUniqueStatement
abbrev singletonNullStatement := Expected.singletonNullStatement

def residueOperationsStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (x y : ℤ_[p]),
    residue p m 0 = 0 ∧ residue p m 1 = 1 ∧
    residue p m (x + y) = residue p m x + residue p m y ∧
    residue p m (-x) = -residue p m x ∧
    residue p m (x * y) = residue p m x * residue p m y

def unitDecompositionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : ℤ_[p]), x ≠ 0 →
    ∃ (a : ℕ) (u : ℤ_[p]ˣ),
      valuation p x = (a : ℤ) ∧ x = (p : ℤ_[p]) ^ a * u ∧
      ∃ v : (m : ℕ) → ZMod (p ^ m),
        (∀ m, residue p m (u : ℤ_[p]) * v m = 1) ∧
        (∀ m n : ℕ, m ≤ n → ZMod.cast (v n) = v m)

/-- Evaluation of a word with its least significant digit first. -/
def prefixResidue (p n : ℕ) (d : Fin n → Fin p) : ZMod (p ^ n) :=
  (Nat.ofDigits p (List.ofFn fun i => (d i).val) : ℕ)

def prefixResidueType := ∀ (p n : ℕ), (Fin n → Fin p) → ZMod (p ^ n)

/-- The product law of independent uniform base-`p` digits. -/
noncomputable def digitLaw (p : ℕ) [Fact p.Prime] : Measure (ℕ → Fin p) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact Measure.infinitePi fun _ : ℕ => uniformOn (univ : Set (Fin p))

def digitLawType := ∀ (p : ℕ) [Fact p.Prime], Measure (ℕ → Fin p)

def prefixResidueBijectiveStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), Function.Bijective (prefixResidue p n)

def digitLawHaarStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ e : (ℕ → Fin p) ≃ᵐ ℤ_[p],
    (∀ (d : ℕ → Fin p) (n : ℕ), residue p n (e d) = prefixResidue p n (fun i => d i)) ∧
    Measure.map e (digitLaw p) = haar p

def valuationDigitsStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (d : ℕ → Fin p),
    (∀ n : ℕ, residue p n x = prefixResidue p n (fun i => d i)) →
    ∀ a : ℕ, (a : WithTop ℤ) ≤ valuation p x ↔ ∀ i : Fin a, (d i).val = 0

end OrdinaryV89.ApPadicSpec
