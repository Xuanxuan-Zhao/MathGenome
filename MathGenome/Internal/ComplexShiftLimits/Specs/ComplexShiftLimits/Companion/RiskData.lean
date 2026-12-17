import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMarkChange

/-! The window, conditional risk and group costs in companion equations
(window), (drops) and (inter). Marks and offsets are separate coordinates.
The product with one replaced marginal supplies the expectation in (inter). -/

open MeasureTheory OrdinaryV89

namespace ComplexShiftLimits.Companion.RiskDataSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingVersionsSpec

noncomputable section

universe u
abbrev offsetLawType := CodingRiskSpec.offsetLawType
def offsetLawValue : offsetLawType := CodingRiskSpec.offsetLaw

abbrev windowSampleLawType := CodingRiskSpec.windowSampleLawType.{u}
def windowSampleLawValue : windowSampleLawType := @CodingRiskSpec.windowSampleLaw

abbrev windowType := CodingRiskSpec.windowType.{u}
def windowValue : windowType := @CodingRiskSpec.window

abbrev positionScoreType := CodingRiskSpec.positionScoreType.{u}
def positionScoreValue : positionScoreType := @CodingRiskSpec.positionScore

abbrev revealedIndicesType := CodingRiskSpec.revealedIndicesType.{u}
def revealedIndicesValue : revealedIndicesType := @CodingRiskSpec.revealedIndices

abbrev finiteInformationType := CodingRiskSpec.finiteInformationType.{u}
def finiteInformationValue : finiteInformationType := @CodingRiskSpec.finiteInformation

abbrev revelationInformationType := CodingRiskSpec.revelationInformationType.{u}
def revelationInformationValue : revelationInformationType := @CodingRiskSpec.revelationInformation

abbrev finitePredictionType := CodingRiskSpec.finitePredictionType.{u}
def finitePredictionValue : finitePredictionType := @CodingRiskSpec.finitePrediction

abbrev finiteRiskType := CodingRiskSpec.finiteRiskType.{u}
def finiteRiskValue : finiteRiskType := @CodingRiskSpec.finiteRisk

abbrev riskType := CodingRiskSpec.riskType.{u}
def riskValue : riskType := @CodingRiskSpec.risk

abbrev integratedRiskType := CodingRiskSpec.integratedRiskType.{u}
def integratedRiskValue : integratedRiskType := @CodingRiskSpec.integratedRisk

abbrev scoreLevelsType := CodingRiskSpec.scoreLevelsType.{u}
def scoreLevelsValue : scoreLevelsType := @CodingRiskSpec.scoreLevels

abbrev orderedScoresType := CodingRiskSpec.orderedScoresType.{u}
def orderedScoresValue : orderedScoresType := @CodingRiskSpec.orderedScores

abbrev scoreGroupType := CodingRiskSpec.scoreGroupType.{u}
def scoreGroupValue : scoreGroupType := @CodingRiskSpec.scoreGroup

abbrev riskDropType := CodingRiskSpec.riskDropType.{u}
def riskDropValue : riskDropType := @CodingRiskSpec.riskDrop

abbrev groupPrimesType := CodingRiskSpec.groupPrimesType.{u}
def groupPrimesValue : groupPrimesType := @CodingRiskSpec.groupPrimes

abbrev markCostType := CodingRiskSpec.markCostType.{u}
def markCostValue : markCostType := @CodingRiskSpec.markCost

def alphabetType := ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}, Observable P → Finset ℝ
def alphabetValue : alphabetType := @CodingVersionsSpec.alphabet

def patternType := ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
  (O : Observable P) (A : Finset ℤ), Ω → Pattern O A
def patternValue : patternType := @CodingVersionsSpec.pattern

def jointMassType := ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
  (O : Observable P), ℕ → ℤ → (A : Finset ℤ) → Pattern O A → ↥(alphabet O) → Ω → ℝ
def jointMassValue : jointMassType := @CodingVersionsSpec.jointMass

def tableMeanType := ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
  (O : Observable P), ℕ → ℤ → (A : Finset ℤ) → Pattern O A → Ω → ℝ
def tableMeanValue : tableMeanType := @CodingVersionsSpec.tableMean

def tablePredictionType := CodingRiskSpec.finitePredictionType.{u}
def tablePredictionValue : tablePredictionType := @CodingVersionsSpec.tablePrediction

def tableRiskType := CodingRiskSpec.finiteRiskType.{u}
def tableRiskValue : tableRiskType := @CodingVersionsSpec.tableRisk

def positivePrimesType := ∀ {Ω : Type u} [MeasurableSpace Ω], PrefixModel Ω →
  (H : ℕ) → (C₀ : ℝ) → Marks H C₀ → Ω → ℤ → Finset (pool H C₀)
def positivePrimesValue : positivePrimesType := @CodingVersionsSpec.positivePrimes

def upperMarkLawType := Measure ℝ
def upperMarkLawValue : upperMarkLawType := CodingMarkChangeSpec.upperMarkLaw

def upperMarksLawType := (H : ℕ) → (C₀ D₀ : ℝ) → pool H C₀ → Measure (Marks H C₀)
def upperMarksLawValue : upperMarksLawType := CodingMarkChangeSpec.upperMarksLaw

/-- Average with only the mark at the specified prime drawn uniformly on `[1/2, 1]`. -/
def upperMarkExpectationType := (H : ℕ) → (C₀ D₀ : ℝ) → pool H C₀ → (Marks H C₀ → ℝ) → ℝ
def upperMarkExpectationValue : upperMarkExpectationType := fun H C₀ D₀ p F => ∫ w, F w ∂CodingMarkChangeSpec.upperMarksLaw H C₀ D₀ p

def mem_window : Prop :=
  CodingRiskSpec.windowMemStatement.{u}

def zero_mem_window : Prop :=
  CodingRiskSpec.zeroMemWindowStatement.{u}

def tableVersions : Prop :=
  CodingVersionsSpec.TableVersions.{u}

def selectedVersions : Prop :=
  CodingVersionsSpec.SelectedVersions.{u}

def offsetLawProbability : Prop :=
  IsProbabilityMeasure offsetLawValue

def upperMarkLawProbability : Prop :=
  IsProbabilityMeasure upperMarkLawValue

def windowSampleLawProbability : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixModel Ω) (k : Cutoff)
    (H : ℕ) (C₀ D₀ : ℝ), markProbability H D₀ ∈ Set.Icc 0 1 →
    IsProbabilityMeasure (windowSampleLawValue P k H C₀ D₀)

def upperMarksMarginal : Prop :=
  ∀ (H : ℕ) (C₀ D₀ : ℝ) (p q : pool H C₀),
    markProbability H D₀ ∈ Set.Icc 0 1 →
    Measure.map (fun w : Marks H C₀ => w q) (upperMarksLawValue H C₀ D₀ p) =
      if q = p then upperMarkLawValue else singleMarkLaw H D₀

end

end ComplexShiftLimits.Companion.RiskDataSpec
