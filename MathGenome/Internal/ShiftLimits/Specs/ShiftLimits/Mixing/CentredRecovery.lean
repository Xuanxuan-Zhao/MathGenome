import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CentredProjection
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRaw

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal

namespace ShiftLimits.CentredRecoverySpec

open OrdinaryV89.AffineRecords (PositiveRecord)
open OrdinaryV89.AffineFieldsSpec (shiftAt)
open OrdinaryV89.AffinePredictionSpec (cutoff largePrimes law rowMean)
open OrdinaryV89.AffineRecoverSpec (recoveryWeight)
open OrdinaryV89.CodingModelSpec (Cutoff)
open VaryingRecordsSpec (Model)

noncomputable section

variable {k : ℕ} {hk : 2 ≤ k}

abbrev primeScale (q : Nat.Primes) : ℕ+ := ⟨q.val, q.property.pos⟩

def dividedCutoff (P : ℕ+) (q : Nat.Primes) : Cutoff :=
  ⟨(P.val : ℝ) / (2 * (q.val : ℝ)),
    div_pos (Nat.cast_pos.mpr P.property) (by positivity [q.property.pos])⟩

def centreCutoff : Cutoff := ⟨1 / 4, by norm_num⟩

/-- The class of records with `q ∣ z+i`. -/
def rowEvent (A : Model k hk) (q : Nat.Primes) (i : ℕ) : Set (PositiveRecord k) :=
  shiftAt A (i : ℤ) ⁻¹' A.prefixModel.toPrefixData.phase (primeScale q)

def timeEvent (A : Model k hk) (q : Nat.Primes) : Set (PositiveRecord k) :=
  {y | A.prefixModel.u y ≤ (q.val : ℝ) / 4}

/-- Divide after shifting to the selected row. The inverse's arbitrary
extension off the divisible class has no effect on the conditional laws. -/
def divideAt (A : Model k hk) (q : Nat.Primes) (i : ℕ) (y : PositiveRecord k) :
    PositiveRecord k :=
  OrdinaryV89.CodingRawSpec.inverse A.prefixModel.toPrefixData (primeScale q)
    (A.prefixModel.dilationInverse (primeScale q)) (shiftAt A (i : ℤ) y)

def conditionalLawsStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} (A : Model k hk) (P : ℕ+) (q : Nat.Primes),
    q ∈ largePrimes P → ∀ i : ℕ,
    let M := A.prefixModel.M (cutoff P)
    let E := rowEvent A q i
    let C := timeEvent A q
    M E = (q.val : ℝ≥0∞)⁻¹ ∧
    Measure.map (divideAt A q i) (cond M E) = A.prefixModel.M (dividedCutoff P q) ∧
    cond M E C = ENNReal.ofReal ((q.val : ℝ) / (2 * (P.val : ℝ))) ∧
    Measure.map (divideAt A q i) (cond (cond M E) C) = A.prefixModel.M centreCutoff

/-- The original recovery coefficient applied to the centred projected readings. -/
def siteProduct (A : Model k hk) (μ : ℂ) (h : Fin k → ℤ)
    (hh : Function.Injective h) (h₀ : ∀ j : Fin k, j.val = 0 → h j = 0)
    (q : Nat.Primes) (i : ℕ) (y : PositiveRecord k) : ℂ :=
  recoveryWeight A (CentredSpec.correlationData h hh h₀) q i y *
    ∏ j, CentredSpec.projectedReading A μ j
      (shiftAt A ((i : ℤ) + (q.val : ℤ) * h j) y)

def recoverSiteStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} (A : Model k hk) (μ : ℂ), ‖μ‖ ≤ 1 →
    ∀ (h : Fin k → ℤ) (hh : Function.Injective h) (h₀ : ∀ j : Fin k, j.val = 0 → h j = 0)
      (P : ℕ+) (q : Nat.Primes), q ∈ largePrimes P → ∀ i : ℕ,
    (∫ y, siteProduct A μ h hh h₀ q i y
      ∂cond (A.prefixModel.M (cutoff P)) (rowEvent A q i)) =
      ((q.val : ℂ) / (2 * (P.val : ℂ))) * CentredSpec.correlation A μ h

def recoverCorrelationStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} {Aux : Type} [MeasurableSpace Aux]
    (A : Model k hk) (μ : ℂ), ‖μ‖ ≤ 1 →
    ∀ (h : Fin k → ℤ) (hh : Function.Injective h) (h₀ : ∀ j : Fin k, j.val = 0 → h j = 0)
      (P J : ℕ+) (ν : Measure Aux) [IsProbabilityMeasure ν]
      (q : Nat.Primes), q ∈ largePrimes P →
    (∫ x, rowMean ℂ P J q (A.prefixModel.z x.1)
      (fun i => siteProduct A μ h hh h₀ q i.val x.1) ∂law A P ν) =
      ((q.val : ℂ) / (2 * (P.val : ℂ))) * CentredSpec.correlation A μ h

end

end ShiftLimits.CentredRecoverySpec
