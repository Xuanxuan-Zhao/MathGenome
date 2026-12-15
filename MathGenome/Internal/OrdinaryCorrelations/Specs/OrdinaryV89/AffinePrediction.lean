import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineFields
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRows

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace OrdinaryV89.AffinePredictionSpec

open AffineModelSpec AffineRecords

noncomputable section

/-- The fixed separation between the two prime scales. -/
def AdmissibleB (B : ℕ) : Prop :=
  64 ≤ B ∧ ∃ b : ℕ, B = 2 ^ b

/-- The prime family `(P,2P]`. -/
def largePrimes (P : ℕ+) : Finset Nat.Primes := by
  classical
  exact (Finset.Ioc P.val (2 * P.val)).subtype Nat.Prime

/-- The prime family `(P/B,2P/B]`. Integer division gives the endpoint cutoffs for integral primes. -/
def smallPrimes (B : ℕ) (P : ℕ+) : Finset Nat.Primes := by
  classical
  exact ((Finset.Ioc (P.val / B) (2 * P.val / B)).subtype Nat.Prime)

def cutoff (P : ℕ+) : CodingModelSpec.Cutoff :=
  ⟨(P.val : ℝ) / 2, div_pos (Nat.cast_pos.mpr P.property) (by norm_num)⟩

abbrev Sample (k : ℕ) (Aux : Type) := PositiveRecord k × Aux

variable {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]

/-- Draw the affine record at cutoff `P/2` and independently draw the auxiliary sample. -/
def law (A : Model v) (P : ℕ+) (ν : Measure Aux) : Measure (Sample k Aux) :=
  (A.prefixModel.M (cutoff P)).prod ν

/-- The measurable space obtained by completing the sample law. -/
abbrev completedSpace (A : Model v) (P : ℕ+) (ν : Measure Aux) :
    MeasurableSpace (Sample k Aux) :=
  inferInstanceAs (MeasurableSpace (NullMeasurableSpace (Sample k Aux) (law A P ν)))

/-- A joint assignment of all residue phases in a finite family. -/
abbrev PhaseVector (V : Finset Nat.Primes) := (p : ↥V) → Fin p.val.val

/-- The joint phase consists of the representatives of `-z mod p`. -/
def jointPhase (V : Finset Nat.Primes) (z : ProfiniteInt) : PhaseVector V :=
  fun p =>
    letI : NeZero p.val.val := ⟨p.val.property.ne_zero⟩
    CodingRowsSpec.phase p.val.val z

/-- The product-uniform mass of any one full phase assignment. -/
def phaseMass (V : Finset Nat.Primes) : ℝ≥0∞ :=
  ∏ p : ↥V, (p.val.val : ℝ≥0∞)⁻¹

/-- Background and message at one scale. The product law of the phases is tested
against every background event, hence is conditional on the background alone.
The uniform alphabet can be obtained by numbering the possible labels within each background. -/
structure PredictionContext (A : Model v) (d₀ : ℕ+) (B : ℕ) (P : ℕ+)
    (ν : Measure Aux) where
  auxiliary_probability : IsProbabilityMeasure ν
  background : MeasurableSpace (Sample k Aux)
  background_le : background ≤ completedSpace A P ν
  time_readable : Measurable[background] (fun x => A.prefixModel.u x.1)
  phases_readable : Measurable[background] (fun x : Sample k Aux => x.1.val.2.2.1)
  residue_readable :
    letI : NeZero d₀.val := ⟨d₀.property.ne'⟩
    Measurable[background] (fun x => ProfiniteInt.residue d₀.val (A.prefixModel.z x.1))
  phase_law : ∀ (s : Set (Sample k Aux)), MeasurableSet[background] s →
    ∀ α : PhaseVector (largePrimes P ∪ smallPrimes B P),
      law A P ν (s ∩ {x | jointPhase (largePrimes P ∪ smallPrimes B P)
        (A.prefixModel.z x.1) = α}) =
      law A P ν s * phaseMass (largePrimes P ∪ smallPrimes B P)
  messageCount : ℕ+
  message : Sample k Aux → Fin messageCount.val
  message_measurable : Measurable[completedSpace A P ν] message

/-- The labels of positive conditional probability, as a finite set depending on
the background. The completion allows messages measurable modulo null sets. -/
def conditionalMessageSupport {A : Model v} {d₀ : ℕ+} {B : ℕ} {P : ℕ+}
    {ν : Measure Aux} (C : PredictionContext A d₀ B P ν) (x : Sample k Aux) :
    Finset (Fin C.messageCount.val) := by
  classical
  let μ : Measure[completedSpace A P ν] (Sample k Aux) := (law A P ν).completion
  exact Finset.univ.filter (fun m =>
    0 < condExp C.background μ (({y | C.message y = m} : Set (Sample k Aux)).indicator (fun _ => (1 : ℝ))) x)

/-- Row and interval means at the starred length `L_* = PJ`. -/
def rowMean (K : Type*) [Field K] (P J : ℕ+) (p : Nat.Primes)
    (z : ProfiniteInt) (F : Fin (P * J).val → K) : K :=
  letI : NeZero (P * J).val := ⟨(P * J).property.ne'⟩
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  CodingRowsSpec.rowAverage K (P * J).val p.val z F

def intervalMean (K : Type*) [Field K] (P J : ℕ+) (F : Fin (P * J).val → K) : K :=
  letI : NeZero (P * J).val := ⟨(P * J).property.ne'⟩
  CodingRowsSpec.intervalAverage K (P * J).val F

/-- Uniform mean over a prime family. -/
def primeMean (K : Type*) [Field K] (V : Finset Nat.Primes) (F : Nat.Primes → K) : K :=
  (1 / (V.card : K)) * ∑ p ∈ V, F p

/-- The common vector word at both scales. A decoder for each hypothetical
message can use the background. The actual message can use the whole sample. -/
structure VectorPrediction (A : Model v) (d₀ : ℕ+) (B : ℕ) (P J : ℕ+)
    (ν : Measure Aux) where
  context : PredictionContext A d₀ B P ν
  decode : Fin context.messageCount.val → Sample k Aux → Fin k → Fin (P * J).val → ℂ
  decode_measurable : ∀ m j i, Measurable[context.background] (fun x => decode m x j i)
  decode_bounded : ∀ m x j i, ‖decode m x j i‖ ≤ 1

variable {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}

/-- The word with the actual message substituted. -/
def word (D : VectorPrediction A d₀ B P J ν) (x : Sample k Aux) :
    Fin k → Fin (P * J).val → ℂ :=
  D.decode (D.context.message x) x

/-- The total per-position discrepancy from the shifted projected readings. -/
def discrepancy (D : VectorPrediction A d₀ B P J ν) (x : Sample k Aux)
    (i : Fin (P * J).val) : ℝ :=
  ∑ j : Fin k, ‖word D x j i - AffineFieldsSpec.shiftedProjectedReading A j i.val x.1‖

/-- The sum of the expected row errors at the two scales, for the same word. -/
def combinedError (D : VectorPrediction A d₀ B P J ν) : ℝ :=
  (∫ x, primeMean ℝ (largePrimes P) (fun q =>
    rowMean ℝ P J q (A.prefixModel.z x.1) (discrepancy D x)) ∂law A P ν) +
  (∫ x, primeMean ℝ (smallPrimes B P) (fun r =>
    rowMean ℝ P J r (A.prefixModel.z x.1) (discrepancy D x)) ∂law A P ν)

/-- The logarithm of the uniform alphabet bound divided by `P / log P`. -/
def messageRate (C : PredictionContext A d₀ B P ν) : ℝ :=
  Real.log (C.messageCount.val : ℝ) / ((P.val : ℝ) / Real.log (P.val : ℝ))

/-- Extension of a finite word to signed sites, with zero outside its interval. -/
def zeroExtendWord {L : ℕ} (F : Fin L → ℂ) (i : ℤ) : ℂ :=
  if 0 ≤ i then
    if h : i.toNat < L then F ⟨i.toNat, h⟩ else 0
  else 0

/-- The site with offset `i` inside the block starting at `bP`. -/
def blockIndex (P J : ℕ+) (b : Fin J.val) (i : Fin P.val) : Fin (P * J).val :=
  ⟨b.val * P.val + i.val, by
    change b.val * P.val + i.val < P.val * J.val
    calc
      b.val * P.val + i.val < b.val * P.val + P.val := Nat.add_lt_add_left i.isLt _
      _ = (b.val + 1) * P.val := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ J.val * P.val := Nat.mul_le_mul_right _ b.isLt
      _ = P.val * J.val := Nat.mul_comm _ _⟩

/-- The first component of block `b`, as a word of length `P`. -/
def firstBlock (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k)
    (x : Sample k Aux) (b : Fin J.val) (i : Fin P.val) : ℂ :=
  word D x ⟨0, hk⟩ (blockIndex P J b i)

def admissibleBType := ℕ → Prop
def largePrimesType := ℕ+ → Finset Nat.Primes
def smallPrimesType := ℕ → ℕ+ → Finset Nat.Primes
def cutoffType := ℕ+ → CodingModelSpec.Cutoff
def sampleType := ℕ → Type → Type
def lawType := ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux],
  Model v → ℕ+ → Measure Aux → Measure (Sample k Aux)
def completedSpaceType := ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux],
  Model v → ℕ+ → Measure Aux → MeasurableSpace (Sample k Aux)
def phaseVectorType := Finset Nat.Primes → Type
def jointPhaseType := ∀ V : Finset Nat.Primes, ProfiniteInt → PhaseVector V
def phaseMassType := Finset Nat.Primes → ℝ≥0∞
def predictionContextType := ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux],
  Model v → ℕ+ → ℕ → ℕ+ → Measure Aux → Type
def predictionContextValue : predictionContextType := @PredictionContext

def rowMeanType := ∀ (K : Type*) [Field K] (P J : ℕ+),
  Nat.Primes → ProfiniteInt → (Fin (P * J).val → K) → K
def intervalMeanType := ∀ (K : Type*) [Field K] (P J : ℕ+), (Fin (P * J).val → K) → K
def primeMeanType := ∀ (K : Type*) [Field K], Finset Nat.Primes → (Nat.Primes → K) → K
def vectorPredictionType := ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux],
  Model v → ℕ+ → ℕ → ℕ+ → ℕ+ → Measure Aux → Type
def vectorPredictionValue : vectorPredictionType := @VectorPrediction

def wordType := ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
  {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux},
  VectorPrediction A d₀ B P J ν → Sample k Aux → Fin k → Fin (P * J).val → ℂ
def discrepancyType := ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
  {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux},
  VectorPrediction A d₀ B P J ν → Sample k Aux → Fin (P * J).val → ℝ
def combinedErrorType := ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
  {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux},
  VectorPrediction A d₀ B P J ν → ℝ
def messageRateType := ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
  {A : Model v} {d₀ : ℕ+} {B : ℕ} {P : ℕ+} {ν : Measure Aux},
  PredictionContext A d₀ B P ν → ℝ
def zeroExtendWordType := ∀ {L : ℕ}, (Fin L → ℂ) → ℤ → ℂ
def blockIndexType := ∀ P J : ℕ+, Fin J.val → Fin P.val → Fin (P * J).val
def firstBlockType := ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
  {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux},
  VectorPrediction A d₀ B P J ν → 0 < k → Sample k Aux → Fin J.val → Fin P.val → ℂ

def memLargePrimesStatement : Prop :=
  ∀ (P : ℕ+) (p : Nat.Primes), p ∈ largePrimes P ↔ P.val < p.val ∧ p.val ≤ 2 * P.val

def memSmallPrimesStatement : Prop :=
  ∀ (B : ℕ) (P : ℕ+) (p : Nat.Primes), 0 < B →
    (p ∈ smallPrimes B P ↔ P.val < B * p.val ∧ B * p.val ≤ 2 * P.val)

def wordBoundedStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
    (D : VectorPrediction A d₀ B P J ν) (x : Sample k Aux) (j : Fin k) (i : Fin (P * J).val),
    ‖word D x j i‖ ≤ 1

def conditionalMessageSupportType := ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    {A : Model v} {d₀ : ℕ+} {B : ℕ} {P : ℕ+} {ν : Measure Aux}
    (C : PredictionContext A d₀ B P ν), Sample k Aux → Finset (Fin C.messageCount.val)

/-- A uniform conditional bound permits a common alphabet of that size. The
background can recover the original label from the new label almost surely. -/
def relabelMessagesStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    {A : Model v} {d₀ : ℕ+} {B : ℕ} {P : ℕ+} {ν : Measure Aux}
    (C : PredictionContext A d₀ B P ν) (M : ℕ+),
    (∀ᵐ x ∂law A P ν, (conditionalMessageSupport C x).card ≤ M.val) →
    ∃ (C' : PredictionContext A d₀ B P ν)
      (back : Fin C'.messageCount.val → Sample k Aux → Fin C.messageCount.val),
      C'.background = C.background ∧ C'.messageCount = M ∧
      (∀ m, Measurable[C.background] (back m)) ∧
      (∀ᵐ x ∂law A P ν, back (C'.message x) x = C.message x)

/-- The relabeling preserves the simultaneous word and both expected row errors. -/
def relabelPredictionStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
    (D : VectorPrediction A d₀ B P J ν) (M : ℕ+),
    (∀ᵐ x ∂law A P ν, (conditionalMessageSupport D.context x).card ≤ M.val) →
    ∃ D' : VectorPrediction A d₀ B P J ν,
      D'.context.background = D.context.background ∧ D'.context.messageCount = M ∧
      word D' =ᵐ[law A P ν] word D ∧ combinedError D' = combinedError D

end

end OrdinaryV89.AffinePredictionSpec
