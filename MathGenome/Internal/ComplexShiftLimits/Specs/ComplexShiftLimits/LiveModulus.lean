import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Radial
import Mathlib.Data.Nat.Factorization.Basic

namespace ComplexShiftLimits.LiveModulusSpec

noncomputable section

open ResidueSpec (ProfiniteInt primesThrough residue)
open RadialSpec (radialLiveSet)

open Classical in
/-- The bad primes dividing the conductor or at most the degree bound plus two. -/
def liveModulusPrimes (B : Set Nat.Primes) (k : ℕ) (q : ℕ+) : Finset Nat.Primes :=
  (((q : ℕ).primeFactors.subtype Nat.Prime) ∪ primesThrough (k + 2)).filter (· ∈ B)

/-- The modulus of the live progression classes. The conductor argument can
also be the least common multiple of a finite family of conductors. -/
def liveModulus (B : Set Nat.Primes) (k : ℕ) (q : ℕ+) : ℕ+ :=
  ⟨∏ p ∈ liveModulusPrimes B k q, p.val ^ max 1 ((q : ℕ).factorization p.val),
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ p.prop.ne_zero)⟩

/-- The unit residue classes modulo the live modulus. -/
def liveResidues (B : Set Nat.Primes) (k : ℕ) (q : ℕ+) :
    Set (ZMod (liveModulus B k q : ℕ)) :=
  {x | IsUnit x}

abbrev liveModulusPrimesType := type_of% @liveModulusPrimes
abbrev liveModulusType := type_of% @liveModulus
abbrev liveResiduesType := type_of% @liveResidues

def memLiveModulusPrimesStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (q : ℕ+) (p : Nat.Primes),
    p ∈ liveModulusPrimes B k q ↔ p ∈ B ∧ (p.val ∣ (q : ℕ) ∨ p.val ≤ k + 2)

open Classical in
def liveModulusFactorizationStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (q : ℕ+) (p : Nat.Primes),
    (liveModulus B k q : ℕ).factorization p.val =
      if p ∈ liveModulusPrimes B k q then max 1 ((q : ℕ).factorization p.val) else 0

def primeDvdLiveModulusStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (q : ℕ+) (p : Nat.Primes),
    p.val ∣ (liveModulus B k q : ℕ) ↔ p ∈ liveModulusPrimes B k q

def liveModulusEmptyStatement : Prop :=
  ∀ (k : ℕ) (q : ℕ+), liveModulus ∅ k q = 1

def memLiveResiduesIffStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (q : ℕ+) (z : ProfiniteInt),
    residue (liveModulus B k q : ℕ) z ∈ liveResidues B k q ↔
      ∀ p ∈ liveModulusPrimes B k q, residue p.val z ≠ 0

def liveResidueOfLiveStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (q : ℕ+) (z : ProfiniteInt),
    z ∈ radialLiveSet B → residue (liveModulus B k q : ℕ) z ∈ liveResidues B k q

end
end ComplexShiftLimits.LiveModulusSpec
