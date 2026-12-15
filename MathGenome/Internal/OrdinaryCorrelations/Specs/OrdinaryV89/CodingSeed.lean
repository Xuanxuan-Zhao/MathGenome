import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApEntropyDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingObservable
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingWeight

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace OrdinaryV89.CodingSeedSpec

open CodingModelSpec CodingObservableSpec

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The prefix law extended to the common reference completion.
The identity from the prefix's own completion is measurable by absolute continuity. -/
def completedPrefix (P : PrefixData Ω) (t : Cutoff) : @Measure Ω P.completedSpace :=
  @Measure.map Ω Ω
    (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M t))))
    P.completedSpace id (P.M t).completion

/-- The information available to the decoder of a finite message. -/
@[instance_reducible] def decoderInformation (P : PrefixData Ω) (F : ℝ) {k : ℕ} (C : Ω → Fin k) :
    MeasurableSpace Ω :=
  P.lowPrimeInformation F ⊔ MeasurableSpace.comap C inferInstance

/-- Conditional message entropy in nats, under the indicated prefix. -/
def messageEntropy (P : PrefixData Ω) (t : Cutoff) (F : ℝ) {k : ℕ}
    (C : Ω → Fin k) : ℝ :=
  @ApEntropyDefsSpec.conditionalEntropyReal (Fin k) Ω P.completedSpace
    (completedPrefix P t) (P.lowPrimeInformation F) C

/-- The mean weighted squared reconstruction error in (zero). -/
def weightedError {P : PrefixModel Ω} (O : Observable P)
    (t : Cutoff) (ρ : ProfiniteInt → ℝ) {n : ℕ} (Y : Ω → Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, P.toPrefixData.expectation t
    (fun x => ρ (P.z x + (i.val : ProfiniteInt)) * |word O n x i - Y x i| ^ 2)) / n

/-- The initial approximation at accuracy `η` from §2.2. A finite message is
represented by an index in a finite alphabet. -/
structure Seed {P : PrefixModel Ω} (O : Observable P) (η : ℝ) where
  eta_pos : 0 < η
  T₀ : Cutoff
  T₀_ge_one : 1 ≤ T₀.val
  π₀ : CodingWeightSpec.DivisorLaw
  support_range : ∀ e ∈ π₀.mass.support,
    (e.val : ℝ) ∈ Set.Icc T₀.val (5 * T₀.val / 4)
  primes : Finset Nat.Primes
  divisor_primes : π₀.usesPrimes primes
  F₀ : ℝ
  primes_le : ∀ p ∈ primes, (p.val : ℝ) ≤ F₀
  wIn : CodingWeightSpec.Cutoff primes
  cutoff_mass : 1 - η ≤ ∫ z, wIn.toFun z ∂ProfiniteInt.haar
  M₀ : ℝ
  M₀_ge_one : 1 ≤ M₀
  weight_bounds : ∀ z, CodingWeightSpec.weight π₀ wIn z ∈ Set.Icc (0 : ℝ) M₀
  n : ℕ
  n_pos : 0 < n
  alphabetSize : ℕ
  message : Ω → Fin alphabetSize
  message_readable : P.toPrefixData.Readable P.toPrefixData.completedSpace message
  Y : Ω → Fin n → ℝ
  decoder_readable : P.toPrefixData.Readable
    (decoderInformation P.toPrefixData F₀ message) Y
  word_bound : ∀ x i, |Y x i| ≤ 1
  error_le : weightedError O T₀ (CodingWeightSpec.weight π₀ wIn) Y ≤ η
  entropy_le : M₀ * (messageEntropy P.toPrefixData T₀ F₀ message + 1) / n ≤ η

/-- The initial weight `ρ`. -/
def Seed.rho {P : PrefixModel Ω} {O : Observable P} {η : ℝ} (s : Seed O η) :
    ProfiniteInt → ℝ :=
  CodingWeightSpec.weight s.π₀ s.wIn

/-- The initial conditional entropy `K₀`. -/
def Seed.K₀ {P : PrefixModel Ω} {O : Observable P} {η : ℝ} (s : Seed O η) : ℝ :=
  messageEntropy P.toPrefixData s.T₀ s.F₀ s.message

/-- Initial approximations along a sequence decreasing to zero.
The lower prime bound applies to the weight and the divisors. -/
def HasSeeds {P : PrefixModel Ω} (O : Observable P) : Prop :=
  ∃ (η : ℕ → ℝ) (s : ∀ j, Seed O (η j)),
    Antitone η ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ bound : ℕ, ∀ᶠ j in atTop, CodingWeightSpec.primesAbove (s j).primes bound

def completedPrefixType :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω),
    Cutoff → @Measure Ω P.completedSpace

def decoderInformationType :=
  ∀ {Ω : Type*} [MeasurableSpace Ω], PrefixData Ω → ℝ →
    ∀ {k : ℕ}, (Ω → Fin k) → MeasurableSpace Ω

def messageEntropyType :=
  ∀ {Ω : Type*} [MeasurableSpace Ω], PrefixData Ω → Cutoff → ℝ →
    ∀ {k : ℕ}, (Ω → Fin k) → ℝ

def weightedErrorType :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω},
    Observable P → Cutoff → (ProfiniteInt → ℝ) → ∀ {n : ℕ}, (Ω → Fin n → ℝ) → ℝ

def seedType :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}, Observable P → ℝ → Type _

def seedValue : seedType := @Seed

def rhoType :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {O : Observable P} {η : ℝ},
    Seed O η → ProfiniteInt → ℝ

def entropyType :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {O : Observable P} {η : ℝ},
    Seed O η → ℝ

def hasSeedsType :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}, Observable P → Prop

def completedPrefixApplyStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω) (t : Cutoff) {s : Set Ω},
    MeasurableSet[P.completedSpace] s → completedPrefix P t s = P.M t s

def completedPrefixProbabilityStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω) (t : Cutoff),
    IsProbabilityMeasure (completedPrefix P t)

def decoderInformationLeCompletedStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω) (F : ℝ) {k : ℕ} (C : Ω → Fin k),
    P.Readable P.completedSpace C → decoderInformation P F C ≤ P.completedSpace

end
end OrdinaryV89.CodingSeedSpec
