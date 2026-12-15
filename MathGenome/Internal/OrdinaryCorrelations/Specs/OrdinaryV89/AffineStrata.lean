import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineFields

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Function

namespace OrdinaryV89.AffineStrataSpec

open AffineRecords AffineModelSpec AffineFieldsSpec CodingRawSpec

noncomputable section

variable {k : ℕ} {v : Factors k} (A : Model v)

abbrev Point := PositiveRecord k

/-- Records with no zero local coordinate at the selected primes. -/
def finitePart (J : Finset Nat.Primes) : Set (Point (k := k)) :=
  {y | ∀ p ∈ J, A.prefixModel.z y p ≠ 0}

/-- The (J)-part of the residue, on the locus where its valuations are finite.
The chosen totalization uses the library's natural-valued valuation at zero. -/
def smoothPart (J : Finset Nat.Primes) (y : Point (k := k)) : ℕ+ :=
  ⟨∏ p ∈ J, p.val ^ (A.prefixModel.z y p).valuation,
    Finset.prod_pos fun p _ => pow_pos p.property.pos _⟩

/-- Records whose residues are coprime to all selected primes. -/
def unitLocus (J : Finset Nat.Primes) : Set (Point (k := k)) :=
  {y | ∀ p ∈ J, y ∉ A.prefixModel.toPrefixData.phase ⟨p.val, p.property.pos⟩}

/-- The finite-valuation stratum of a given (J)-part. -/
def stratum (J : Finset Nat.Primes) (a : ℕ+) : Set (Point (k := k)) :=
  finitePart A J ∩ {y | smoothPart A J y = a}

/-- Divide by the (J)-part using the given measurable inverse on its phase. -/
def orbitBase (J : Finset Nat.Primes) (y : Point (k := k)) : Point (k := k) :=
  inverse A.prefixModel.toPrefixData (smoothPart A J y)
    (A.prefixModel.dilationInverse (smoothPart A J y)) y

/-- The exponential weight at the dilated time. -/
def weight (a : ℕ+) (y : Point (k := k)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(a.val : ℝ) * A.prefixModel.u y))

def finitePartType := ∀ {k : ℕ} {v : Factors k}, Model v → Finset Nat.Primes → Set (PositiveRecord k)
def smoothPartType := ∀ {k : ℕ} {v : Factors k},
  Model v → Finset Nat.Primes → PositiveRecord k → ℕ+
def stratumType := ∀ {k : ℕ} {v : Factors k},
  Model v → Finset Nat.Primes → ℕ+ → Set (PositiveRecord k)
def orbitBaseType := ∀ {k : ℕ} {v : Factors k},
  Model v → Finset Nat.Primes → PositiveRecord k → PositiveRecord k
def weightType := ∀ {k : ℕ} {v : Factors k}, Model v → ℕ+ → PositiveRecord k → ℝ≥0∞

def finiteAEStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes),
    (∀ᵐ y ∂raw A.prefixModel.toPrefixData, y ∈ finitePart A J) ∧
    ∀ᵐ y ∂reference A, y ∈ finitePart A J

def partitionStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes),
    (∀ a, MeasurableSet (stratum A J a)) ∧
    Pairwise (Disjoint on stratum A J) ∧
    (⋃ a : smoothScales J, stratum A J a.val) = finitePart A J

def stratumChangeStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes) (a : smoothScales J),
    let P := A.prefixModel.toPrefixData
    stratum A J a.val ⊆ P.phase a.val ∧
    P.D a.val ⁻¹' stratum A J a.val = unitLocus A J ∧
    MeasurePreserving (P.D a.val) ((raw P).restrict (unitLocus A J))
      ((raw P).restrict (stratum A J a.val))

def orbitBaseStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes),
    let P := A.prefixModel.toPrefixData
    Measurable (orbitBase A J) ∧
    (∀ a : smoothScales J, ∀ᵐ x ∂(raw P).restrict (unitLocus A J),
      orbitBase A J (P.D a.val x) = x) ∧
    ∀ᵐ y ∂reference A, orbitBase A J y ∈ unitLocus A J ∧
      P.D (smoothPart A J y) (orbitBase A J y) = y ∧
      ∀ p ∈ J, orbitBase A J (P.D ⟨p.val, p.property.pos⟩ y) = orbitBase A J y

def integralStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes)
    (G : PositiveRecord k → ℝ≥0∞), AEMeasurable G (reference A) →
    (∫⁻ y, G y ∂reference A) =
      ∫⁻ x in unitLocus A J, (∑' a : smoothScales J,
        weight A a.val x * G (A.prefixModel.D a.val x)) ∂raw A.prefixModel.toPrefixData

def weightSumStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes) (x : PositiveRecord k),
    0 < (∑' a : smoothScales J, weight A a.val x) ∧
      (∑' a : smoothScales J, weight A a.val x) < ∞

end
end OrdinaryV89.AffineStrataSpec
