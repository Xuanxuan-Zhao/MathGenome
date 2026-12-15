import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePrediction
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineMarked
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineShort

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

namespace OrdinaryV89.AffineRowDescentSpec

open AffineRecords AffineModelSpec AffineFieldsSpec CodingModelSpec AffinePredictionSpec
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position conjugateAt)

noncomputable section

def rowPhase (r : ℕ+) (z : ProfiniteInt) (a : ℕ) : Fin r.val :=
  letI : NeZero r.val := ⟨r.property.ne'⟩
  CodingRowsSpec.phase r.val (z + (a : ProfiniteInt))

def rowLength (P r : ℕ+) (α : Fin r.val) : ℕ :=
  ((Finset.Ico (0 : ℤ) (P.val : ℤ)).filter
    (fun i => i % (r.val : ℤ) = (α.val : ℤ))).card

def dividedCutoff (P r : ℕ+) : Cutoff :=
  ⟨(P.val : ℝ) / (2 * r.val), by positivity⟩

def rowNorm {k : ℕ} {v : Factors k} (A : Model v) (j : Fin k)
    (P r : ℕ+) (a : ℕ) (y : PositiveRecord k) : ℝ :=
  let α := rowPhase r (A.prefixModel.z y) a
  blockGowers k (rowLength P r α) (fun i =>
    shiftedProjectedReading A j ((a : ℤ) + α.val + (r.val : ℤ) * i) y)

def markedMean {k : ℕ} {v : Factors k} (A : Model v) (j : Fin k)
    (P r : ℕ+) (a : ℕ) (y : PositiveRecord k) (G : IntegerSequence) : ℂ := by
  classical
  letI : NeZero r.val := ⟨r.property.ne'⟩
  exact (∑ c ∈ cubes k P.val,
    if ProfiniteInt.Divides r.val (A.prefixModel.z y + (a : ProfiniteInt) + (c.1 : ProfiniteInt))
    then (r.val : ℂ) * ∏ ω : CubeVertex k,
      if ω = ∅ then shiftedProjectedReading A j ((a : ℤ) + c.1) y
      else conjugateAt ω (G (position c.1 c.2 ω))
    else 0) / ((cubes k P.val).card : ℂ)

def rowBoundsStatement : Prop :=
  ∀ (B : ℕ) (P : ℕ+) (r : Nat.Primes), AdmissibleB B → r ∈ smallPrimes B P →
    ∀ α : Fin r.val,
      (B : ℝ) / 2 - 1 ≤ (rowLength P ⟨r.val, r.property.pos⟩ α : ℝ) ∧
      rowLength P ⟨r.val, r.property.pos⟩ α ≤ B + 1

def markedBoundStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ {v : Factors k} (A : Model v) (j : Fin k) (P r : ℕ+)
      (hr : r.val ≤ P.val) (a : ℕ) (y : PositiveRecord k),
      (∀ i, 0 ≤ i → i < (P.val : ℤ) →
        ‖shiftedProjectedReading A j ((a : ℤ) + i) y‖ ≤ 1) →
      ∀ G : IntegerSequence, (∀ i, 0 ≤ i → i < (P.val : ℤ) → ‖G i‖ ≤ 1) →
      ‖markedMean A j P r a y G‖ ≤ C * rowNorm A j P r a y

/-- Forward parametrization of the conditional law, by dilation and the inverse shift. -/
def conditionalPhaseLawStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (P r : ℕ+) (a : ℕ) (α : Fin r.val),
    Measure.map (fun x => shiftAt A (-((a : ℤ) + α.val)) (A.prefixModel.D r x))
      (A.prefixModel.M (dividedCutoff P r)) =
      cond (A.prefixModel.M (cutoff P)) {y | rowPhase r (A.prefixModel.z y) a = α}

/-- Under the parametrization the projected row agrees with the initial projected word. -/
def conditionalRowStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (j : Fin k)
    (P r : ℕ+) (a : ℕ) (α : Fin r.val),
    ∀ᵐ x ∂A.prefixModel.M (dividedCutoff P r), ∀ i : ℤ,
      shiftedProjectedReading A j ((a : ℤ) + α.val + (r.val : ℤ) * i)
        (shiftAt A (-((a : ℤ) + α.val)) (A.prefixModel.D r x)) =
      shiftedProjectedReading A j i x

def expectedMarkedBoundStatement : Prop :=
  ∀ k : ℕ, ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {v : Factors (k + 2)} (A : Model v) {Aux : Type} [MeasurableSpace Aux]
      (ν : Measure Aux) [IsProbabilityMeasure ν] (B : ℕ) (P J : ℕ+)
      (r : Nat.Primes) (b : Fin J.val),
      ∀ hB : AdmissibleB B, r ∈ smallPrimes B P →
      ∀ (m : ℕ), 0 < m → 4 * m ≤ B →
      ∀ G : Sample (k + 2) Aux → IntegerSequence,
        (∀ i, AEMeasurable (fun x => G x i) (law A P ν)) →
        (∀ᵐ x ∂law A P ν, ∀ i, 0 ≤ i → i < (P.val : ℤ) → ‖G x i‖ ≤ 1) →
        (∫ x, ‖markedMean A 0 P ⟨r.val, r.property.pos⟩ (b.val * P.val) x.1 (G x)‖
            ∂law A P ν) ≤
          C₁ * (4 * A.prefixModel.toPrefixData.expectation
            ⟨(B : ℝ), Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 64) hB.1)⟩
            (fun y => blockGowers (k + 2) m (fun i => centralReading 0 (shiftAt A i y).val)) +
            C₂ * (m : ℝ) / (B : ℝ)) ^ ((2 ^ (k + 2) : ℝ)⁻¹)

end
end OrdinaryV89.AffineRowDescentSpec
