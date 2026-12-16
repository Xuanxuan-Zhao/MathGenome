import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDescent
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRowLaws

open MeasureTheory
open scoped ENNReal

namespace ShiftLimits.Coding.DescentSpec

open OrdinaryV89
open CodingModelSpec CodingCodeSpec CodingObservableSpec
open CodingRowsSpec CodingDescentSpec

universe u

/-- The types and values use the canonical profinite coordinates and row
operations from MathGenome. -/
def phaseType := CodingRowsSpec.phaseType
def rowIndicesType := CodingRowsSpec.rowIndicesType
def rowAverageType := CodingRowsSpec.rowAverageType.{u}
def phaseAverageType := CodingRowsSpec.phaseAverageType.{u}
def intervalAverageType := CodingRowsSpec.intervalAverageType.{u}
def primeWeightType := CodingRowsSpec.primeWeightType.{u}

noncomputable def phaseValue : phaseType := @CodingRowsSpec.phase
noncomputable def rowIndicesValue : rowIndicesType := @CodingRowsSpec.rowIndices
noncomputable def rowAverageValue : rowAverageType := @CodingRowsSpec.rowAverage
noncomputable def phaseAverageValue : phaseAverageType := @CodingRowsSpec.phaseAverage
noncomputable def intervalAverageValue : intervalAverageType := @CodingRowsSpec.intervalAverage
noncomputable def primeWeightValue : primeWeightType := @CodingRowsSpec.primeWeight

def descendType := CodingDescentSpec.descendType.{u}
def rowMessageType := CodingDescentSpec.rowMessageType.{u}
def rowWordType := CodingDescentSpec.rowWordType.{u}

noncomputable def descendValue : descendType := @CodingDescentSpec.descend
noncomputable def rowMessageValue : rowMessageType := @CodingDescentSpec.rowMessage
noncomputable def rowWordValue : rowWordType := @CodingDescentSpec.rowWord

/-- After conditioning on any phase, recentering and division give the prefix at (pT/s). -/
def lawStatement : Prop := CodingDescentSpec.lawStatement.{u}

/-- The exact prefix density and the sharp domination factor (s/p). -/
def densityStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N) (p s : ℕ+), p.val ≤ s.val →
    P.M (downstairsCutoff D p s) =
        ENNReal.ofReal ((s.val : ℝ) / p.val) •
          (P.M D.T).restrict (P.toPrefixData.cutoffEvent (downstairsCutoff D p s)) ∧
      P.M (downstairsCutoff D p s) ≤ ENNReal.ofReal ((s.val : ℝ) / p.val) • P.M D.T

/-- The prior after division can be recovered from the original prior and the phase. -/
def informationStatement : Prop := CodingDescentSpec.informationStatement.{u}

/-- Each row index has a downstairs index below (N). The letter and prediction
acquire the prescribed sign, and the block weight is preserved. -/
def coordinatesStatement : Prop := CodingDescentSpec.coordinatesStatement.{u}

/-- The signed row prediction is readable from the prior, phase, and pulled message. -/
def readableStatement : Prop := CodingDescentSpec.readableStatement.{u}

/-- The conditional entropy of the pulled message is at most `C₁ K`
when `p ≤ s ≤ C₁ p`. -/
def entropyStatement : Prop := CodingDescentSpec.entropyStatement.{u}

/-- The expected row error uses the normalization (s/(Np)) and has bound
((s/p)^2) times the downstairs weighted absolute error. -/
def errorStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N) (p s : ℕ+) (O : Observable P), p.val ≤ s.val →
    (∀ q ∈ D.primes, ¬q.val ∣ s.val) →
    letI : NeZero s.val := ⟨s.property.ne'⟩
    letI : NeZero (N.val * p.val) := ⟨Nat.mul_ne_zero N.property.ne' p.property.ne'⟩
    (∫ x, rowAverage ℝ (N.val * p.val) s.val (P.z x) (fun i =>
      blockWeight D (P.z x + (i.val : ProfiniteInt)) *
        |word O (N.val * p.val) x i - rowWord D O p s x i|)
      ∂P.M (scaleCutoff p D.T)) ≤ ((s.val : ℝ) / p.val) ^ 2 * absoluteError D O

/-- The normalized count has expectation one under every prefix law.
The interval length can be any positive integer, including (Np). -/
def rowMeanStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : PrefixData Ω) (t : Cutoff)
    (L s : ℕ) [NeZero L] [NeZero s],
    (∫ x, rowAverage ℝ L s (P.z x) (fun _ => 1) ∂P.M t) = 1

def rowIntersectionStatement : Prop := CodingRowLawsSpec.rowIntersectionStatement

def rowAverageAtPhaseStatement : Prop := CodingRowsSpec.rowAverageAtPhaseStatement.{u}

def primeWeightMeanStatement : Prop := CodingRowLawsSpec.primeWeightMeanStatement

def primeWeightSecondMomentStatement : Prop :=
  CodingRowLawsSpec.primeWeightSecondMomentStatement

def primeWeightsIndependentStatement : Prop := CodingRowLawsSpec.primeWeightsIndependentStatement

end ShiftLimits.Coding.DescentSpec
