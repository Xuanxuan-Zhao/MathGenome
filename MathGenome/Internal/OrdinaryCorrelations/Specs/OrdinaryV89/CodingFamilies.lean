import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTable

namespace OrdinaryV89.CodingFamiliesSpec

open Filter CodingTableSpec CodingTestsSpec
open scoped BigOperators

noncomputable section

/-- List (A_j,D_j,\mathcal Q,\mathcal R,\mathcal T), listing (D_1=A_1) only once. -/
abbrev Family (κ : ℝ) :=
  Fin (height κ) ⊕ ({j : Fin (height κ) // j.val ≠ 0} ⊕ TestFamily)

def primes {κ : ℝ} {N : ℕ} (B : ℕ) (a : Table κ N) :
    Family κ → Finset Nat.Primes
  | .inl j => A a j
  | .inr (.inl j) => D a j.val
  | .inr (.inr t) => testPrimes B (scale a) t

def firstSteps {κ : ℝ} {N : ℕ} (a : Table κ N) (j : Fin (height κ)) :
    Finset ℕ := Finset.univ.image (levelStep (a := a) (j := j))

def primesType := type_of% @primes
def firstStepsType := type_of% @firstSteps

def nonemptyStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ᶠ N : ℕ in atTop, Nonempty (Table κ N) ∧
      ∀ (a : Table κ N) (f : Family κ), (primes B a f).Nonempty

def scaleStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ a : Table κ N,
        c * Real.log N ^ 5 ≤ Real.log (scale a : ℝ) ∧
        Real.log (scale a : ℝ) ≤ C * Real.log N ^ 5

def separationStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ᶠ N : ℕ in atTop, ∀ a : Table κ N,
      (∀ f g : Family κ, f ≠ g → Disjoint (primes B a f) (primes B a g)) ∧
      (∀ (f : Family κ) (p : Nat.Primes), p ∈ primes B a f → (2 * N)^3 < p.val)

def stepsStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
      ∃ C₁ : ℕ, 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop, ∀ a : Table κ N,
        (∀ (j : Fin (height κ)) (x : LevelDraw a j),
          scale a ≤ levelStep x ∧ levelStep x ≤ C₁ * scale a) ∧
        (∀ (t : TestFamily) (d : ℕ), d ∈ testDilates E t →
          ∀ p ∈ testPrimes B (scale a) t,
            scale a ≤ d * p.val ∧ d * p.val ≤ C₁ * scale a)

def firstStepCountStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (a : Table κ N) (j : Fin (height κ)), j.val = 0 →
        ((firstSteps a j).card : ℝ) ≤ C * scale a * (N : ℝ) ^ (-gamma κ * height κ) ∧
        ((firstSteps a j).card : ℝ) ≤ C * scale a * (N : ℝ) ^ (-25 : ℝ)

/-- For nonempty families the bound on every member is equivalent to the bound on the maximum. -/
def coefficientsStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ a : Table κ N,
      (∀ (j : Fin (height κ)) (p : Nat.Primes), p ∈ A a j →
        (p.val : ℝ) / (A a j).card ≤
          C * (Real.log N) ^ (if j.val = 0 then 5 else 3 : ℕ) * (N : ℝ) ^ gamma κ) ∧
      (∀ (j : Fin (height κ)) (p : Nat.Primes), p ∈ primeBin (a.1 j).val →
        (p.val : ℝ) / (primeBin (a.1 j).val).card ≤
          C * (Real.log N) ^ (if j.val = 0 then 5 else 3 : ℕ)) ∧
      (∀ (j : Fin (height κ)) (p : Nat.Primes), j.val ≠ 0 → p ∈ D a j →
        (p.val : ℝ) / (D a j).card ≤ C * Real.log N ^ 5) ∧
      (∀ (t : TestFamily) (p : Nat.Primes), p ∈ testPrimes B (scale a) t →
        (p.val : ℝ) / (testPrimes B (scale a) t).card ≤ C * Real.log N ^ 5)

end
end OrdinaryV89.CodingFamiliesSpec
