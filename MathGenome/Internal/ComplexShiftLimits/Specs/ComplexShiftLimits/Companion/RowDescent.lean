import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CommonData
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Descent

open MeasureTheory OrdinaryV89
open scoped ENNReal

namespace ComplexShiftLimits.Companion.RowDescentSpec

noncomputable section

universe u

open CodingCodeSpec (Block absoluteError)
open CodingDescentSpec (downstairsCutoff)
open CodingModelSpec (PrefixModel scaleCutoff)
open CodingObservableSpec (Observable)

abbrev descendType := CodingDescentSpec.descendType
def descendValue : descendType := @CodingDescentSpec.descend

abbrev backgroundType := type_of% @CodingDescentSpec.background
@[instance_reducible] def backgroundValue : backgroundType := @CodingDescentSpec.background

abbrev rowMessageType := CodingDescentSpec.rowMessageType
def rowMessageValue : rowMessageType := @CodingDescentSpec.rowMessage

abbrev rowWordType := CodingDescentSpec.rowWordType
def rowWordValue : rowWordType := @CodingDescentSpec.rowWord

/-- The same shorter prefix is obtained in every phase class. -/
def lawStatement : Prop := ShiftLimits.Coding.DescentSpec.lawStatement.{u}

/-- The phase-dependent descent also has the shorter prefix law before conditioning. -/
def unconditionalLawStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} {N : ℕ+}
    (D : Block M N) (p s : ℕ+),
    MeasurePreserving (CodingDescentSpec.descend M s)
      (M.M (scaleCutoff p D.T)) (M.M (downstairsCutoff D p s))

/-- The density is the ratio of the cutoffs on the shorter prefix and zero
outside it. The shorter prefix is dominated by any allowed multiple of the
original prefix. -/
def densityStatement : Prop := CodingDescentSpec.densityStatement.{u}

/-- The upstairs prior and the phase recover the downstairs prior modulo null
sets. The step may have prime factors greater than the block length. -/
def informationStatement : Prop := ShiftLimits.Coding.DescentSpec.informationStatement.{u}

/-- Each position on the row has an index below `N` downstairs. The letter
and prediction carry the sign of the step, and the translated weight agrees. -/
def coordinatesStatement : Prop := ShiftLimits.Coding.DescentSpec.coordinatesStatement.{u}

/-- The row word is readable from the upstairs prior, phase, and descended message. -/
def readableStatement : Prop := ShiftLimits.Coding.DescentSpec.readableStatement.{u}

/-- The conditional entropy of the descended message is at most the original
message entropy times the upper bound for the step-to-scale ratio. -/
def entropyStatement : Prop := ShiftLimits.Coding.DescentSpec.entropyStatement.{u}

/-- The expected weighted row error is bounded by the absolute code error
times the square of the step-to-scale ratio. -/
def errorStatement : Prop := ShiftLimits.Coding.DescentSpec.errorStatement.{u}

/-- Replacing the step-to-scale ratio by its upper bound gives the last
inequality in the row error estimate. -/
def errorComparisonStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} {N : ℕ+}
    (D : Block M N) (p s : ℕ+) (O : Observable M) (c : ℝ),
    (s.val : ℝ) ≤ c * p.val →
    ((s.val : ℝ) / p.val) ^ 2 * absoluteError D O ≤ c ^ 2 * absoluteError D O

end

end ComplexShiftLimits.Companion.RowDescentSpec
