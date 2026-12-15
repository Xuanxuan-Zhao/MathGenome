import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCentre

namespace OrdinaryV89.AffineGroupsSpec

noncomputable section

/-- The coefficients of a single reading. A family of readings may repeat them. -/
structure Reading where
  slope : ℕ+
  intercept : ℤ
  intercept_ne_zero : intercept ≠ 0

/-- A partition indexed by reading and extra-prime slot, chosen independently of (z). -/
structure PrimePartition (P : Finset Nat.Primes) (r h : ℕ) where
  groups : Fin r × Fin h → Finset Nat.Primes
  disjoint : Pairwise fun i j => Disjoint (groups i) (groups j)
  cover : Finset.univ.biUnion groups = P

/-- The lower endpoint of the prime window exceeds every coefficient in absolute value. -/
def readingsBelow {r : ℕ} (readings : Fin r → Reading) (Y : ℝ) : Prop :=
  ∀ l, ((readings l).slope : ℕ) < Y ∧ ((readings l).intercept.natAbs : ℝ) < Y

/-- The affine argument (az+be) tested by an individual reading. -/
def affineValue (reading : Reading) (e : ℕ+) (z : ProfiniteInt) : ProfiniteInt :=
  ((reading.slope : ℕ) : ProfiniteInt) * z +
    (reading.intercept : ProfiniteInt) * ((e : ℕ) : ProfiniteInt)

/-- Divisibility in the shared profinite residue model, at a prime index. -/
def primeDivides (p : Nat.Primes) (z : ProfiniteInt) : Prop :=
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  ProfiniteInt.Divides p.val z

/-- The target reciprocal mass of one group. -/
def beta (lambda₀ : ℝ) (r : ℕ) : ℝ :=
  lambda₀ / (↑(r * AffineCentreSpec.extraCount lambda₀) : ℝ)

/-- The fixed constant (c=(1-exp(-\beta))^{rh}). -/
def gateConstant (lambda₀ : ℝ) (r : ℕ) : ℝ :=
  (1 - Real.exp (- beta lambda₀ r)) ^ (r * AffineCentreSpec.extraCount lambda₀)

/-- The event indicated by (G_e), including the initial divisibility check. -/
def divisionHit {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
    (readings : Fin r → Reading) (e : ℕ+) (z : ProfiniteInt) : Prop :=
  letI : NeZero (e : ℕ) := ⟨e.ne_zero⟩
  ProfiniteInt.Divides (e : ℕ) z ∧
    ∀ i, ∃ p ∈ partition.groups i, ¬ primeDivides p z ∧
      primeDivides p (affineValue (readings i.1) e z)

/-- The event indicated by (G), with the intercept unscaled. -/
def hit {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
    (readings : Fin r → Reading) (z : ProfiniteInt) : Prop :=
  ∀ i, ∃ p ∈ partition.groups i, primeDivides p (affineValue (readings i.1) 1 z)

open Classical in
def divisionGate {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
    (readings : Fin r → Reading) (e : ℕ+) (z : ProfiniteInt) : ℝ :=
  if divisionHit partition readings e z then 1 else 0

open Classical in
def gate {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
    (readings : Fin r → Reading) (z : ProfiniteInt) : ℝ :=
  if hit partition readings z then 1 else 0

/-- The average over eligible divisors. Real division gives zero for an empty list. -/
def gateAverage {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
    (readings : Fin r → Reading) (E : Finset ℕ+) (b : ℕ) (z : ProfiniteInt) : ℝ :=
  (∑ e ∈ AffineCentreSpec.eligibleDivisors E P b z, divisionGate partition readings e z) /
    (AffineCentreSpec.eligibleCount E P b z : ℝ)

def readingType := Type
def readingValue : readingType := Reading
def primePartitionType := Finset Nat.Primes → ℕ → ℕ → Type
def primePartitionValue : primePartitionType := PrimePartition
def readingsBelowType := ∀ {r : ℕ}, (Fin r → Reading) → ℝ → Prop
def affineValueType := Reading → ℕ+ → ProfiniteInt → ProfiniteInt
def primeDividesType := Nat.Primes → ProfiniteInt → Prop
def betaType := ℝ → ℕ → ℝ
def gateConstantType := ℝ → ℕ → ℝ
def divisionHitType := ∀ {P : Finset Nat.Primes} {r h : ℕ},
  PrimePartition P r h → (Fin r → Reading) → ℕ+ → ProfiniteInt → Prop
def hitType := ∀ {P : Finset Nat.Primes} {r h : ℕ},
  PrimePartition P r h → (Fin r → Reading) → ProfiniteInt → Prop
def divisionGateType := ∀ {P : Finset Nat.Primes} {r h : ℕ},
  PrimePartition P r h → (Fin r → Reading) → ℕ+ → ProfiniteInt → ℝ
def gateType := ∀ {P : Finset Nat.Primes} {r h : ℕ},
  PrimePartition P r h → (Fin r → Reading) → ProfiniteInt → ℝ
def gateAverageType := ∀ {P : Finset Nat.Primes} {r h : ℕ},
  PrimePartition P r h → (Fin r → Reading) → Finset ℕ+ → ℕ → ProfiniteInt → ℝ

def gateConstantPosStatement : Prop :=
  ∀ (lambda₀ : ℝ) (r : ℕ), 0 < lambda₀ → 0 < r → 0 < gateConstant lambda₀ r

def gateAverageEmptyStatement : Prop :=
  ∀ {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
    (readings : Fin r → Reading) (E : Finset ℕ+) (b : ℕ) (z : ProfiniteInt),
    AffineCentreSpec.eligibleCount E P b z = 0 → gateAverage partition readings E b z = 0

def measurableDivisionGateStatement : Prop :=
  ∀ {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
    (readings : Fin r → Reading) (e : ℕ+), Measurable (divisionGate partition readings e)

def measurableGateStatement : Prop :=
  ∀ {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
    (readings : Fin r → Reading), Measurable (gate partition readings)

def measurableGateAverageStatement : Prop :=
  ∀ {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
    (readings : Fin r → Reading) (E : Finset ℕ+) (b : ℕ),
    Measurable (gateAverage partition readings E b)

end

end OrdinaryV89.AffineGroupsSpec
