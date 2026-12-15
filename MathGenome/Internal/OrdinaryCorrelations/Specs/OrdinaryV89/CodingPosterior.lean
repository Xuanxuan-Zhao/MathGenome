import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRaw
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDraws
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDivision
import Mathlib.Probability.Moments.Variance

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology ProbabilityTheory

namespace OrdinaryV89.CodingPosteriorSpec

open CodingModelSpec CodingDrawsSpec

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def unitCutoff : Cutoff := ⟨1, zero_lt_one⟩

/-- Encode an integer dilation at the ambient type. Admissible integers are positive. -/
def positiveScale (n : ℕ) : ℕ+ := ⟨max 1 n, lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩

def sample (P : PrefixData Ω) (b : ℕ) (x : Ω × ℕ) : Ω × ℕ :=
  (P.D (positiveScale (b * x.2)) x.1, x.2)

def joint (P : PrefixData Ω) (H b : ℕ) : Measure (Ω × ℕ) :=
  Measure.map (sample P b) ((P.M unitCutoff).prod (auxiliaryLaw H))

def sampleLaw (P : PrefixData Ω) (H b : ℕ) : Measure Ω :=
  (joint P H b).map Prod.fst

def scaledLaw (P : PrefixData Ω) (b d : ℕ) : Measure Ω :=
  (P.M unitCutoff).map (P.D (positiveScale (b * d)))

def densityEvent (P : PrefixData Ω) (b d : ℕ) : Set Ω :=
  P.phase (positiveScale (b * d)) ∩
    P.cutoffEvent (scaleCutoff (positiveScale (b * d)) unitCutoff)

open Classical in
def weight (P : PrefixData Ω) (H b : ℕ) (y : Ω) (d : ℕ) : ℝ≥0∞ :=
  if d ∈ auxiliaryFactors H ∧ y ∈ P.phase (positiveScale d) ∧ P.u y ≤ (b : ℝ) * d
  then (d : ℝ≥0∞)⁻¹ else 0

def totalWeight (P : PrefixData Ω) (H b : ℕ) (y : Ω) : ℝ≥0∞ :=
  ∑ d ∈ auxiliaryFactors H, weight P H b y d

/-- Posterior mass at a single auxiliary integer. The conditional-law statement is
almost everywhere under the marginal of the entire sample. -/
def posterior (P : PrefixData Ω) (H b : ℕ) (y : Ω) (d : ℕ) : ℝ≥0∞ :=
  (totalWeight P H b y)⁻¹ * weight P H b y d

def densityStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (b d : ℕ),
    0 < b → 0 < d →
    scaledLaw P.toPrefixData b d = (CodingRawSpec.raw P.toPrefixData).restrict
      (densityEvent P.toPrefixData b d)

/-- The mass functions are measurable, are a probability distribution almost everywhere,
and disintegrate the joint law on measurable rectangles with an arbitrary sample event. -/
def posteriorStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (H : ℕ) (C : ℝ) (b : ℕ),
    AdmissibleMultiplier H C b → Disjoint (pool H C) (auxiliaryPrimes H) →
    (auxiliaryFactors H).Nonempty →
    let Q := P.toPrefixData
    (∀ d, Measurable fun y => posterior Q H b y d) ∧
    (∀ᵐ y ∂sampleLaw Q H b, (∑ d ∈ auxiliaryFactors H, posterior Q H b y d) = 1) ∧
    ∀ (s : Set Ω), MeasurableSet s → ∀ d : ℕ,
      joint Q H b (s ×ˢ {d}) = ∫⁻ y in s, posterior Q H b y d ∂sampleLaw Q H b

open Classical in
def divide (b : ℕ) (z : ProfiniteInt) : ProfiniteInt :=
  if h : ∃ x, ApDivisionSpec.multiply b x = z then Classical.choose h else 0

abbrev LocalCoordinates (s : Finset Nat.Primes) := (p : s) → PrimeIntegers p.val

def poolCoordinates (P : PrefixData Ω) (H : ℕ) (C : ℝ) (b : ℕ) (y : Ω) :
    LocalCoordinates (pool H C) :=
  fun p => divide b (P.z y) p.val

def auxiliaryCoordinates (P : PrefixData Ω) (H : ℕ) (y : Ω) :
    LocalCoordinates (auxiliaryPrimes H) :=
  fun p => P.z y p.val

def poolHaar (H : ℕ) (C : ℝ) : Measure (LocalCoordinates (pool H C)) :=
  Measure.pi fun p => LocalUniformity.Compatible.haar p.val.val

def poolIndependenceStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (H : ℕ) (C : ℝ) (b : ℕ),
    AdmissibleMultiplier H C b → Disjoint (pool H C) (auxiliaryPrimes H) →
    (auxiliaryFactors H).Nonempty →
    let Q := P.toPrefixData
    let other := fun t : Ω × ℕ => (Q.u t.1, auxiliaryCoordinates Q H t.1, t.2)
    Measurable (poolCoordinates Q H C b) ∧
    (joint Q H b).map (fun t : Ω × ℕ => (poolCoordinates Q H C b t.1, other t)) =
      (poolHaar H C).prod ((joint Q H b).map other)

def chosenPrimes (H d : ℕ) : Finset Nat.Primes :=
  (auxiliaryPrimes H).filter fun p => p.val ∣ d

open Classical in
def hitPrimes (P : PrefixData Ω) (H : ℕ) (y : Ω) : Finset Nat.Primes :=
  (auxiliaryPrimes H).filter fun p =>
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    ProfiniteInt.Divides p.val (P.z y)

def hitEvent (P : PrefixData Ω) (H : ℕ) (E : Finset Nat.Primes) : Set (Ω × ℕ) :=
  {t | hitPrimes P H t.1 = E}

def uniformGivenHitsStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (H : ℕ) (C : ℝ) (b : ℕ),
    AdmissibleMultiplier H C b → Disjoint (pool H C) (auxiliaryPrimes H) →
    (auxiliaryFactors H).Nonempty →
    let Q := P.toPrefixData
    ∀ E : Finset Nat.Primes, joint Q H b (hitEvent Q H E) ≠ 0 →
      (cond (joint Q H b) (hitEvent Q H E)).map (fun t => chosenPrimes H t.2) =
        Measure.uniformOfFinset (E.powersetCard (auxiliaryCount H))

def remainingPrimes (H d : ℕ) : Finset Nat.Primes := auxiliaryPrimes H \ chosenPrimes H d

open Classical in
def hitIndicator (P : PrefixData Ω) (p : Nat.Primes) (y : Ω) : ℝ :=
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  if ProfiniteInt.Divides p.val (P.z y) then 1 else 0

def extraHitCount (P : PrefixData Ω) (H d : ℕ) (y : Ω) : ℝ :=
  ∑ p ∈ remainingPrimes H d, hitIndicator P p y

def extraHitMean (H d : ℕ) : ℝ :=
  ∑ p ∈ remainingPrimes H d, (p.val : ℝ)⁻¹

open scoped ProbabilityTheory in
def extraHitsStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (H : ℕ) (C : ℝ) (b d : ℕ),
    AdmissibleMultiplier H C b → Disjoint (pool H C) (auxiliaryPrimes H) →
    d ∈ auxiliaryFactors H →
    let Q := P.toPrefixData
    let μ := scaledLaw Q b d
    iIndepFun (fun p : remainingPrimes H d => hitIndicator Q p.val) μ ∧
    (∀ p ∈ remainingPrimes H d, μ {y | hitIndicator Q p y = 1} = (p.val : ℝ≥0∞)⁻¹) ∧
    (∫ y, extraHitCount Q H d y ∂μ) = extraHitMean H d ∧
    variance (extraHitCount Q H d) μ ≤ extraHitMean H d

def uniformMeanStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, ∀ d ∈ auxiliaryFactors H,
    |extraHitMean H d - (2 / 15 : ℝ) * logLogHeight H| < ε

end
end OrdinaryV89.CodingPosteriorSpec
