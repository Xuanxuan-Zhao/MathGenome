import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Controlled

open scoped BigOperators

namespace LocalUniformity.ResponsesSpec

noncomputable section

abbrev Label (primes : Finset ℕ) := {p : ℕ // p ∈ primes}

/-- Each residue is represented by its least positive representative minus one. -/
abbrev Residues (primes : Finset ℕ) := (p : Label primes) → Fin p.val

abbrev Rows (primes : Finset ℕ) := Label primes → IntegerSequence

abbrev Sample (primes : Finset ℕ) (m : ℕ) := Fin m → Label primes

/-- The product of the uniform probability laws on the current residues. -/
def residueLaw (primes : Finset ℕ) (_r : Residues primes) : ℝ :=
  ∏ p : Label primes, (p.val : ℝ)⁻¹

/-- The product law on ordered draws with replacement. -/
def sampleLaw {primes : Finset ℕ} {m : ℕ} (ν : ℕ → ℝ) (s : Sample primes m) : ℝ :=
  ∏ j, ν (s j).val

def sampleSize (P h : ℝ) : ℕ :=
  ⌊P * h ^ (-(1 / 2 : ℝ))⌋₊

def absent {primes : Finset ℕ} {m : ℕ} (s : Sample primes m) (q : Label primes) : Prop :=
  q ∉ Set.range s

def empiricalLaw {primes : Finset ℕ} {m : ℕ} (s : Sample primes m) (p : ℕ) : ℝ :=
  ((Finset.univ.filter fun j : Fin m => (s j).val = p).card : ℝ) / m

def grid (N p : ℕ) (r : Fin p) : Finset ℕ :=
  (initialSegment N).filter fun i => (i - 1) % p = r.val

/-- The consecutive index starting from zero at the first positive representative. -/
def progressionIndex (p i : ℕ) : ℤ :=
  ((i - 1) / p : ℕ)

def gridIndicator (p : ℕ) (r : Fin p) (i : ℕ) : ℝ :=
  if (i - 1) % p = r.val then 1 else 0

abbrev windowSize (I : ShortInterval) : ℕ := I.integers.card

def ClippedWeight (N : ℕ) (D₀ : ℝ) (Wc : ℕ → ℝ) : Prop :=
  ∀ i ∈ initialSegment N, 0 ≤ Wc i ∧ Wc i ≤ D₀

def CutoffBounds (D₀ D₁ Q : ℝ) : Prop :=
  1 ≤ D₀ ∧ D₀ ≤ Q ∧ 1 ≤ D₁ ∧ D₁ ≤ Q

def countWeight {primes : Finset ℕ} (ν : ℕ → ℝ) (ρ : Residues primes) (i : ℕ) : ℝ :=
  ∑ p : Label primes, ν p.val * p.val * gridIndicator p.val (ρ p) i

def Count {primes : Finset ℕ} (N : ℕ) (ν : ℕ → ℝ) (ρ : Residues primes) (D₁ : ℝ) : Prop :=
  ∀ i ∈ initialSegment N, countWeight ν ρ i ≤ D₁

/-- The test is evaluated on the consecutive progression index when used in a response.
A class with a fixed degree and exponent may also use a fixed number of factors. -/
def ControlledFamilyAt (k factors : ℕ) (t C : ℝ) (tests : Set IntegerSequence) : Prop :=
  ∀ a ∈ tests, ControlledSpec.IsTestAt.{0,0} k t C a ∨
    ∃ f : Fin factors → IntegerSequence,
      (∀ j, ControlledSpec.IsTestAt.{0,0} k t C (f j)) ∧ ∀ n, a n = ∏ j, f j n

def response {primes : Finset ℕ} (N : ℕ) (ν : ℕ → ℝ) (ρ : Residues primes)
    (Wc : ℕ → ℝ) (a : Rows primes) (q : Label primes) (r : Fin q.val)
    (B : IntegerSequence) : ℂ :=
  ((q.val : ℝ) / N : ℝ) • ∑ i ∈ grid N q.val r,
    ((Wc i : ℂ) * conjugate (B (progressionIndex q.val i))) *
      ∑ p ∈ Finset.univ.erase q,
        (ν p.val * p.val * gridIndicator p.val (ρ p) i : ℝ) •
          a p (progressionIndex p.val i)

/-- The weighted sum of absolute values before either summation cancels. -/
def absoluteMass {primes : Finset ℕ} (N : ℕ) (ν : ℕ → ℝ) (ρ : Residues primes)
    (Wc : ℕ → ℝ) (a : Rows primes) (q : Label primes) (r : Fin q.val)
    (B : IntegerSequence) : ℝ :=
  (q.val : ℝ) / N * ∑ i ∈ grid N q.val r,
    ‖Wc i‖ * ‖B (progressionIndex q.val i)‖ *
      ∑ p ∈ Finset.univ.erase q,
        ‖ν p.val * p.val * gridIndicator p.val (ρ p) i‖ *
          ‖a p (progressionIndex p.val i)‖

/-- The empirical response uses the same formula with the empirical distribution
of the ordered sample, counting repeated draws with their multiplicity. -/
def empiricalResponse {primes : Finset ℕ} {m : ℕ} (N : ℕ) (s : Sample primes m)
    (ρ : Residues primes) (Wc : ℕ → ℝ) (a : Rows primes)
    (q : Label primes) (r : Fin q.val) (B : IntegerSequence) : ℂ :=
  response N (empiricalLaw s) ρ Wc a q r B

/-- The absolute constant in the response mass bound on the local scales. -/
def massConstant : ℝ := 2

/-- Used for labels outside the sample. The supremum ranges over the whole
allowed family on the virtual grid with representative r + 1. -/
def clippedResponse {primes : Finset ℕ} {m : ℕ} (N : ℕ) (s : Sample primes m)
    (ρ : Residues primes) (Wc : ℕ → ℝ) (a : Rows primes) (D₀ D₁ : ℝ)
    (q : Label primes) (r : Fin q.val) (tests : Set IntegerSequence) : ℝ :=
  min (4 * massConstant * D₀ * D₁)
    (sSup ((fun B => ‖empiricalResponse N s ρ Wc a q r B‖) '' tests))

def residueLawType := type_of% @residueLaw
def sampleLawType := type_of% @sampleLaw
def sampleSizeType := type_of% @sampleSize
def absentType := type_of% @absent
def empiricalLawType := type_of% @empiricalLaw
def gridType := type_of% @grid
def progressionIndexType := type_of% @progressionIndex
def gridIndicatorType := type_of% @gridIndicator
def windowSizeType := type_of% @windowSize
def ClippedWeightType := type_of% @ClippedWeight
def CutoffBoundsType := type_of% @CutoffBounds
def countWeightType := type_of% @countWeight
def CountType := type_of% @Count
def ControlledFamilyAtType := type_of% @ControlledFamilyAt
def responseType := type_of% @response
def absoluteMassType := type_of% @absoluteMass
def empiricalResponseType := type_of% @empiricalResponse
def massConstantType := type_of% @massConstant
def clippedResponseType := type_of% @clippedResponse

def residueLawStatement : Prop :=
  ∀ primes : Finset ℕ, (∀ p ∈ primes, Nat.Prime p) →
    IsProbabilityWeight (Finset.univ : Finset (Residues primes)) (residueLaw primes)

def sampleLawStatement : Prop :=
  ∀ (primes : Finset ℕ) (m : ℕ) (ν : ℕ → ℝ), IsProbabilityWeight primes ν →
    IsProbabilityWeight (Finset.univ : Finset (Sample primes m)) (sampleLaw ν)

def empiricalAbsentStatement : Prop :=
  ∀ (primes : Finset ℕ) (m : ℕ) (s : Sample primes m) (q : Label primes),
    absent s q → empiricalLaw s q.val = 0

def empiricalResponseCongrStatement : Prop :=
  ∀ (primes : Finset ℕ) (m N : ℕ) (s : Sample primes m)
    (ρ ρ' : Residues primes) (a a' : Rows primes) (Wc : ℕ → ℝ)
    (q : Label primes) (r : Fin q.val) (B : IntegerSequence),
    (∀ j, ρ (s j) = ρ' (s j)) → (∀ j, a (s j) = a' (s j)) →
    empiricalResponse N s ρ Wc a q r B = empiricalResponse N s ρ' Wc a' q r B

def controlledFamilyStatement : Prop :=
  ∀ (k factors : ℕ) (t C : ℝ) (tests : Set IntegerSequence),
    ControlledFamilyAt k factors t C tests → ∀ B ∈ tests, OneBoundedOnIntegers B

def windowSizeStatement : Prop :=
  ∀ I : ShortInterval, 0 ≤ I.length → |(windowSize I : ℝ) - I.length| ≤ 1

def memGridStatement : Prop :=
  ∀ (N p : ℕ) (r : Fin p) (i : ℕ), i ∈ grid N p r ↔
    i ∈ initialSegment N ∧ i ≡ r.val + 1 [MOD p]

def progressionIndexStatement : Prop :=
  ∀ (N p : ℕ) (r : Fin p) (i : ℕ), i ∈ grid N p r →
    (i : ℤ) = (r.val : ℤ) + 1 + (p : ℤ) * progressionIndex p i

def normResponseStatement : Prop :=
  ∀ (primes : Finset ℕ) (N : ℕ) (ν : ℕ → ℝ) (ρ : Residues primes)
    (Wc : ℕ → ℝ) (a : Rows primes) (q : Label primes) (r : Fin q.val) (B : IntegerSequence),
    ‖response N ν ρ Wc a q r B‖ ≤ absoluteMass N ν ρ Wc a q r B

def absoluteMassLengthStatement : Prop :=
  ∀ (primes : Finset ℕ) (N : ℕ) (ν : ℕ → ℝ) (ρ : Residues primes)
    (Wc : ℕ → ℝ) (a : Rows primes) (q : Label primes) (r : Fin q.val)
    (B : IntegerSequence) (D₀ D₁ : ℝ),
    0 ≤ D₀ → 0 ≤ D₁ → (∀ p ∈ primes, 0 ≤ ν p) →
    ClippedWeight N D₀ Wc → Count N ν ρ D₁ →
    (∀ p, OneBoundedOnIntegers (a p)) → OneBoundedOnIntegers B →
    absoluteMass N ν ρ Wc a q r B ≤ (1 + (q.val : ℝ) / N) * D₀ * D₁

def absoluteMassStatement : Prop :=
  ∀ (primes : Finset ℕ) (N : ℕ) (ν : ℕ → ℝ) (ρ : Residues primes)
    (Wc : ℕ → ℝ) (a : Rows primes) (q : Label primes) (r : Fin q.val)
    (B : IntegerSequence) (D₀ D₁ : ℝ),
    q.val ≤ N → 0 ≤ D₀ → 0 ≤ D₁ → (∀ p ∈ primes, 0 ≤ ν p) →
    ClippedWeight N D₀ Wc → Count N ν ρ D₁ →
    (∀ p, OneBoundedOnIntegers (a p)) → OneBoundedOnIntegers B →
    absoluteMass N ν ρ Wc a q r B ≤ massConstant * D₀ * D₁

end

end LocalUniformity.ResponsesSpec
