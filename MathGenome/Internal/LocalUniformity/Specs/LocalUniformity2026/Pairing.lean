import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Quant

open scoped BigOperators

namespace LocalUniformity.PairingSpec

noncomputable section

abbrev GridArray := ℕ → IntegerSequence

/-- The previous-band weight on integer coordinates, with the same divisibility
convention as on positive integers. -/
def previousGridWeight (old : Option (Finset ℕ × (ℕ → ℝ))) (n : ℤ) : ℝ :=
  QuantSpec.previousWeight old n.natAbs

/-- The contribution of a single grid before multiplying by its label mass. -/
def gridComponent (p : ℕ) (a : IntegerSequence) (n : ℤ) : ℂ :=
  if (p : ℤ) ∣ n then (p : ℂ) * a (n / (p : ℤ)) else 0

def transport (primes : Finset ℕ) (ν : ℕ → ℝ) (a : GridArray) : IntegerSequence :=
  fun n => weightedAverage primes ν (fun p => gridComponent p (a p) n)

def oneGrid (I : ShortInterval) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (a : GridArray) (C : IntegerSequence) : ℂ :=
  weightedAverage primes ν fun p =>
    (I.divide p).average (fun m => a p m * conjugate (C ((p : ℤ) * m))) W

/-- Ordered pairs of labels are evaluated on the interval divided by their
product, including two occurrences of the same prime. -/
def twoGridTerm (I : ShortInterval) (W : ℤ → ℝ)
    (a b : GridArray) (p q : ℕ) : ℂ :=
  (I.divide ((p : ℝ) * q)).average
    (fun m => a p ((q : ℤ) * m) * conjugate (b q ((p : ℤ) * m))) W

def twoGrid (I : ShortInterval) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (a b : GridArray) : ℂ :=
  weightedAverage primes ν fun p =>
    weightedAverage primes ν fun q => twoGridTerm I W a b p q

def previousGridWeightType := Option (Finset ℕ × (ℕ → ℝ)) → ℤ → ℝ
def gridComponentType := ℕ → IntegerSequence → IntegerSequence
def transportType := Finset ℕ → (ℕ → ℝ) → GridArray → IntegerSequence
def oneGridType := ShortInterval → Finset ℕ → (ℕ → ℝ) → (ℤ → ℝ) →
  GridArray → IntegerSequence → ℂ
def twoGridTermType := ShortInterval → (ℤ → ℝ) → GridArray → GridArray → ℕ → ℕ → ℂ
def twoGridType := ShortInterval → Finset ℕ → (ℕ → ℝ) → (ℤ → ℝ) →
  GridArray → GridArray → ℂ

def previousGridWeightDilationStatement : Prop :=
  ∀ (P : ℝ) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (old : Option (Finset ℕ × (ℕ → ℝ))),
    QuantSpec.PrimeBandLaw P primes ν →
    (∀ band law, old = some (band, law) → Disjoint primes band ∧ ∀ r ∈ band, r.Prime) →
    ∀ p ∈ primes, ∀ m : ℤ, previousGridWeight old ((p : ℤ) * m) = previousGridWeight old m

def twoGridHermitianStatement : Prop :=
  ∀ (I : ShortInterval) (primes : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) (a b : GridArray),
    conjugate (twoGrid I primes ν W a b) = twoGrid I primes ν W b a

def oneGridTransportStatement : Prop :=
  ∀ (I : ShortInterval) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (a : GridArray) (C : IntegerSequence),
    (∀ p ∈ primes, p.Prime) →
    (∀ p ∈ primes, ∀ m : ℤ, W ((p : ℤ) * m) = W m) →
    oneGrid I primes ν W a C =
      I.average (fun n => transport primes ν a n * conjugate (C n)) W

def twoGridOffDiagonalStatement : Prop :=
  ∀ (I : ShortInterval) (W : ℤ → ℝ) (a b : GridArray) (p q : ℕ),
    p.Prime → q.Prime → p ≠ q →
    (∀ m : ℤ, W ((p : ℤ) * m) = W m) →
    (∀ m : ℤ, W ((q : ℤ) * m) = W m) →
    twoGridTerm I W a b p q =
      I.average (fun n => gridComponent p (a p) n * conjugate (gridComponent q (b q) n)) W

def twoGridSplitStatement : Prop :=
  ∀ (I : ShortInterval) (primes : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) (a b : GridArray),
    (∀ p ∈ primes, p.Prime) →
    (∀ p ∈ primes, ∀ m : ℤ, W ((p : ℤ) * m) = W m) →
    twoGrid I primes ν W a b =
      (∑ p ∈ primes, ∑ q ∈ primes.erase p, ((ν p : ℂ) * (ν q : ℂ)) *
        I.average (fun n => gridComponent p (a p) n * conjugate (gridComponent q (b q) n)) W) +
      ∑ p ∈ primes, (ν p : ℂ) ^ 2 * (I.divide ((p : ℝ) ^ 2)).average
        (fun m => a p ((p : ℤ) * m) * conjugate (b p ((p : ℤ) * m))) W

def transportedDiagonalStatement : Prop :=
  ∀ (I : ShortInterval) (W : ℤ → ℝ) (a b : GridArray) (p : ℕ),
    p.Prime → (∀ m : ℤ, W ((p : ℤ) * m) = W m) →
    I.average (fun n => gridComponent p (a p) n * conjugate (gridComponent p (b p) n)) W =
      (p : ℂ) * (I.divide p).average (fun m => a p m * conjugate (b p m)) W

end
end LocalUniformity.PairingSpec
