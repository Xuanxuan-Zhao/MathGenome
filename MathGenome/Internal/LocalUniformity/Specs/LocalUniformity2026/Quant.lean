import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bands
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter MeasureTheory
open scoped BigOperators Topology

namespace LocalUniformity.QuantSpec

noncomputable section

universe u
variable {ι : Type u}

/-- The filter for estimates uniform over admissible data at large t. -/
def temperatureFilter (t : ι → ℝ) (admissible : Set ι) : Filter ι :=
  comap t atTop ⊓ 𝓟 admissible

/-- One fixed exponent bounds the entire family. -/
def QBound (l : Filter ι) (t f : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, |f i| ≤ Real.exp (t i ^ C)

def Negligible (l : Filter ι) (t f : ι → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ i in l, |f i| ≤ K * Real.exp (-(t i ^ A))

/-- The logarithmic form of f = g ^ o(1). -/
def Subpower (l : Filter ι) (f g : ι → ℝ) : Prop :=
  (∀ᶠ i in l, 0 < f i ∧ 1 < g i) ∧
    Tendsto (fun i => Real.log (f i) / Real.log (g i)) l (𝓝 0)

def GrowthRegime (l : Filter ι) (t h P : ι → ℝ) : Prop :=
  Tendsto t l atTop ∧
    (∀ᶠ i in l, 1 < h i ∧ 1 < P i) ∧
    Tendsto (fun i => Real.log (Real.log (h i)) / (Real.log (t i)) ^ (2 : ℕ)) l (𝓝 1) ∧
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in l, |Real.log (Real.log (P i)) - t i| ≤ K * (Real.sqrt (t i) + 1)

def PrimeBandLaw (P : ℝ) (primes : Finset ℕ) (ν : ℕ → ℝ) : Prop :=
  IsProbabilityWeight primes ν ∧
    ∀ p ∈ primes, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P ∧
      1 / (2 * (primes.card : ℝ)) ≤ ν p ∧ ν p ≤ 2 / (primes.card : ℝ)

def LocalScale (l : Filter ι) (t h P X : ι → ℝ) (primes : ι → Finset ℕ)
    (ν : ι → ℕ → ℝ) : Prop :=
  GrowthRegime l t h P ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ i in l,
    1 < X i ∧ P i ≤ (Real.log (X i)) ^ (1 / 5 : ℝ) ∧
      PrimeBandLaw (P i) (primes i) (ν i) ∧
      P i * Real.exp (-(t i ^ C₀)) ≤ ((primes i).card : ℝ)

def PreviousPrimeBand (l : Filter ι) (t h R : ι → ℝ)
    (primes : ι → Finset ℕ) (ν : ι → ℕ → ℝ) : Prop :=
  (∀ᶠ i in l, 1 < h i ∧ 0 < R i ∧ PrimeBandLaw (R i) (primes i) (ν i)) ∧
    Tendsto (fun i => Real.log (R i) / Real.log (h i)) l (𝓝 1) ∧
    QBound l t (fun i => R i / ((primes i).card : ℝ))

def locationRange (Z a b : ℝ) : Set ℝ := Set.Icc (a * Z) (b * Z)

/-- The length bounds hold uniformly on the prescribed range `[a * Z, b * Z]`.
At each scale and level the length is fixed or proportional throughout that range. -/
def IntervalRegime (l : Filter ι) (h P X Z : ι → ℝ) (a b : ℝ) (J : ℕ)
    (V : ι → ℕ → ℝ → ℝ) : Prop :=
  0 < a ∧ a ≤ b ∧ 1 ≤ J ∧ ∃ c d B : ℝ, 0 < c ∧ c ≤ d ∧ 0 ≤ B ∧
    ∀ᶠ i in l, 1 < X i ∧ 0 < Z i ∧
      X i * (Real.log (X i)) ^ (-B) ≤ Z i ∧
      Z i ≤ X i * (Real.log (X i)) ^ B ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ J →
        (∀ z ∈ locationRange (Z i) a b, c * (h i * P i ^ j) ≤ V i j z ∧
          V i j z ≤ d * (h i * P i ^ j)) ∧
        ∃ v : ℝ, 0 < v ∧
          ((∀ z ∈ locationRange (Z i) a b, V i j z = v) ∨
            (∀ z ∈ locationRange (Z i) a b, V i j z = v * z))

/-- Restrict this measure to the relevant positive location set. -/
def locationMeasure : Measure ℝ := volume.withDensity (fun z => ENNReal.ofReal z⁻¹)

def currentWeight (primes : Finset ℕ) (ν : ℕ → ℝ) (n : ℕ) : ℝ :=
  primeDrawWeight primes ν 1 n

/-- The optional previous band gives the weight one when absent. Ordered pairs
of previous labels are drawn independently with repetitions. -/
def previousWeight (old : Option (Finset ℕ × (ℕ → ℝ))) (n : ℕ) : ℝ :=
  match old with
  | none => 1
  | some (primes, ν) => primeDrawWeight primes ν 2 n

def temperatureFilterType := ∀ {ι : Type u}, (ι → ℝ) → Set ι → Filter ι
def QBoundType := ∀ {ι : Type u}, Filter ι → (ι → ℝ) → (ι → ℝ) → Prop
def NegligibleType := QBoundType.{u}
def SubpowerType := QBoundType.{u}
def GrowthRegimeType := ∀ {ι : Type u}, Filter ι → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Prop
def PrimeBandLawType := ℝ → Finset ℕ → (ℕ → ℝ) → Prop
def LocalScaleType := ∀ {ι : Type u}, Filter ι → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) →
  (ι → ℝ) → (ι → Finset ℕ) → (ι → ℕ → ℝ) → Prop
def PreviousPrimeBandType := ∀ {ι : Type u}, Filter ι → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) →
  (ι → Finset ℕ) → (ι → ℕ → ℝ) → Prop
def locationRangeType := ℝ → ℝ → ℝ → Set ℝ
def IntervalRegimeType := ∀ {ι : Type u}, Filter ι → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) →
  (ι → ℝ) → ℝ → ℝ → ℕ → (ι → ℕ → ℝ → ℝ) → Prop
def locationMeasureType := Measure ℝ
def currentWeightType := Finset ℕ → (ℕ → ℝ) → ℕ → ℝ
def previousWeightType := Option (Finset ℕ × (ℕ → ℝ)) → ℕ → ℝ

def currentWeightFormulaStatement : Prop :=
  ∀ (primes : Finset ℕ) (ν : ℕ → ℝ) (n : ℕ),
    currentWeight primes ν n = ∑ p ∈ primes, ν p * (if p ∣ n then (p : ℝ) else 0)

def previousWeightFormulaStatement : Prop :=
  (∀ n, previousWeight none n = 1) ∧
    ∀ (primes : Finset ℕ) (ν : ℕ → ℝ) (n : ℕ),
      previousWeight (some (primes, ν)) n =
        ∑ p ∈ primes, ∑ q ∈ primes, (ν p * ν q) *
          (if p * q ∣ n then ((p * q : ℕ) : ℝ) else 0)

def previousWeightDilationStatement : Prop :=
  ∀ (P : ℝ) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (old : Option (Finset ℕ × (ℕ → ℝ))),
    PrimeBandLaw P primes ν →
    (∀ band law, old = some (band, law) → Disjoint primes band ∧ ∀ r ∈ band, r.Prime) →
    ∀ p ∈ primes, ∀ n, previousWeight old (p * n) = previousWeight old n

def residueCoordinateStatement : Prop :=
  ∀ (I : ShortInterval) (n : ℤ),
    n ∈ I.integers ↔ ∃ i ∈ initialSegment I.integers.card, n = ⌊I.v⌋ + (i : ℤ)

def shortLengthSubpowerStatement : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (t h P : ι → ℝ), GrowthRegime l t h P → Subpower l h P

def comparisonLengthStatement : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (t h P : ι → ℝ), GrowthRegime l t h P →
    Tendsto (fun i => h i / P i) l (𝓝 0)

def exponentialSubpowerStatement : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (t h P : ι → ℝ), GrowthRegime l t h P →
    ∀ C : ℝ, Subpower l (fun i => Real.exp (t i ^ C)) h

def inversePowersNegligibleStatement : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (t h P : ι → ℝ), GrowthRegime l t h P →
    ∀ c : ℝ, 0 < c →
      Negligible l t (fun i => h i ^ (-c)) ∧ Negligible l t (fun i => P i ^ (-c))

def logPowersQBoundStatement : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (t h P : ι → ℝ), GrowthRegime l t h P →
    ∀ c : ℝ, QBound l t (fun i => (Real.log (P i)) ^ c)

def previousBandDisjointStatement : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (t h P R : ι → ℝ) (primes old : ι → Finset ℕ)
    (ν μ : ι → ℕ → ℝ), GrowthRegime l t h P → PreviousPrimeBand l t h R old μ →
    (∀ᶠ i in l, PrimeBandLaw (P i) (primes i) (ν i)) →
    ∀ᶠ i in l, Disjoint (primes i) (old i)

end
end LocalUniformity.QuantSpec
