import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TerminalData

open Filter
open LocalUniformity

namespace OrdinaryV89.TransferDataSpec

noncomputable section

-- Positive inputs, real endpoints, and one fixed saving for all fixed D.
abbrev ExactPrimeDilations := DilSpec.ExactPrimeDilations
abbrev TransferAdmissible := DilSpec.TransferAdmissible
abbrev DilationAlong := DilSpec.DilationAlong
abbrev longTwistedSum := @DilSpec.longTwistedSum
abbrev LongTwistBound := DilSpec.LongTwistBound
abbrev LongCriterion := DilSpec.LongCriterion

abbrev TerminalParameters := LocalUniformity.TerminalParameters
abbrev L := SpScaleSpec.L
abbrev N := SpScaleSpec.N
abbrev S := SpScaleSpec.S
abbrev tStar := SpScaleSpec.tStar
abbrev spectralEnvelope := SpScaleSpec.spectralEnvelope
abbrev IsLogarithmicScale := @SpScaleSpec.IsLogarithmicScale
abbrev IsTerminalSize := @TerminalDataSpec.IsTerminalSize
abbrev IsTerminalWeightData := @SpecdefSpec.IsTerminalWeightData
abbrev G₀ := TerminalDataSpec.G₀
abbrev K := TerminalDataSpec.K

/-- The fixed choices of LU §9.2 with the exponent of the adopted paper. -/
def IsAdmissible (t : TerminalParameters) : Prop :=
  2 ≤ t.bGraph ∧ 2 ≤ t.C ∧ 2 ≤ t.C₁ ∧
  t.bGraph + 100 * (G₀ t.C + t.C + 10) / OrdinaryV89.rho0 ≤ t.b₁ ∧
  t.C₁ + 6 < t.A ∧ t.b₁ < t.B₁ ∧ t.B₁ < t.b₂ ∧ t.b₂ < t.B ∧
  t.C + 100 < t.B ∧ 0 < t.aStar ∧ t.aStar < 1 / 10 ∧
  2 ≤ t.sStar ∧ K t + 2 < t.aStar * ((t.sStar : ℝ) - 1)

/-- Fixed parameters, logarithmic terminal size, and moving prime laws. -/
def IsTerminalData {ι : Type*} (l : Filter ι) (t : TerminalParameters)
    (X Y h P : ι → ℝ) (ν : ι → ℕ → ℝ) : Prop :=
  IsAdmissible t ∧ IsTerminalSize l t X Y h ∧
    IsTerminalWeightData l t.aStar t.b₁ t.B₁ t.sStar (some (t.b₂, t.B)) X P ν

-- In Fin 2, indices 0 and 1 refer to the paper's first and second bands.
abbrev band := TerminalDataSpec.band
abbrev mass := TerminalDataSpec.mass
abbrev bandMark := TerminalDataSpec.bandMark
abbrev W₀ := TerminalDataSpec.W₀
abbrev W := TerminalDataSpec.W
abbrev blockBand := TerminalDataSpec.blockBand
abbrev dyadicBlocks := TerminalDataSpec.dyadicBlocks
abbrev primePolynomial := @TerminalDataSpec.primePolynomial
abbrev primeMin := TerminalDataSpec.primeMin

def ν₀ : ℝ := OrdinaryV89.rho0 / 8

/-- A frequency is exceptional if it is in range and a dyadic block in the
first band reaches the threshold. With no blocks this set is empty. -/
def exceptionalFrequencies (t : TerminalParameters) (X Y : ℝ) (a : ArithmeticSequence)
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) : Set ℝ :=
  {v | |v| ≤ Y ^ (t.C₁ + 3) ∧ ∃ k ∈ dyadicBlocks t X 0,
    primeMin t X ^ (-ν₀) ≤ ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a χ v‖}

def admissibleToCompanionStatement : Prop :=
  ∀ t : TerminalParameters, IsAdmissible t → TerminalDataSpec.IsAdmissible t

def terminalDataToCompanionStatement.{u} : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (t : TerminalParameters)
    (X Y h P : ι → ℝ) (ν : ι → ℕ → ℝ),
    IsTerminalData l t X Y h P ν → TerminalDataSpec.IsTerminalData l t X Y h P ν

def memFirstBandStatement : Prop :=
  ∀ (t : TerminalParameters) (X : ℝ) (p : ℕ),
    p ∈ band t X 0 ↔ p.Prime ∧ L X ^ t.b₁ < (p : ℝ) ∧ (p : ℝ) ≤ L X ^ t.B₁

def memSecondBandStatement : Prop :=
  ∀ (t : TerminalParameters) (X : ℝ) (p : ℕ),
    p ∈ band t X 1 ↔ p.Prime ∧ L X ^ t.b₂ < (p : ℝ) ∧ (p : ℝ) ≤ L X ^ t.B

def disjointBandsStatement : Prop :=
  ∀ (t : TerminalParameters) (X : ℝ), IsAdmissible t → 1 ≤ L X →
    Disjoint (band t X 0) (band t X 1)

def weightProductStatement : Prop :=
  ∀ (t : TerminalParameters) (X P : ℝ) (ν : ℕ → ℝ) (n : ℕ),
    W t X P ν n = W₀ t P ν n * bandMark t X 0 n * bandMark t X 1 n

def memDyadicBlocksStatement : Prop :=
  ∀ (t : TerminalParameters) (X : ℝ) (j : Fin 2) (k : ℕ),
    k ∈ dyadicBlocks t X j ↔ (blockBand t X j ((2 : ℝ) ^ k)).Nonempty

def blockLowerBoundStatement : Prop :=
  ∀ (t : TerminalParameters) (X : ℝ) (j : Fin 2) (U : ℝ),
    IsAdmissible t → 1 ≤ L X → (blockBand t X j U).Nonempty →
    primeMin t X / 2 ≤ U

def ExactPrimeDilationsType := type_of% @ExactPrimeDilations
def TransferAdmissibleType := type_of% @TransferAdmissible
def DilationAlongType := type_of% @DilationAlong
def longTwistedSumType := type_of% @longTwistedSum
def LongTwistBoundType := type_of% @LongTwistBound
def LongCriterionType := type_of% @LongCriterion
def TerminalParametersType := type_of% @TerminalParameters
def LType := type_of% @L
def NType := type_of% @N
def SType := type_of% @S
def tStarType := type_of% @tStar
def spectralEnvelopeType := type_of% @spectralEnvelope
def IsLogarithmicScaleType.{u} := type_of% @IsLogarithmicScale.{u}
def IsTerminalSizeType.{u} := type_of% @IsTerminalSize.{u}
def IsTerminalWeightDataType.{u} := type_of% @IsTerminalWeightData.{u}
def G₀Type := type_of% @G₀
def KType := type_of% @K
def IsAdmissibleType := type_of% @IsAdmissible
def IsTerminalDataType.{u} := type_of% @IsTerminalData.{u}
def bandType := type_of% @band
def massType := type_of% @mass
def bandMarkType := type_of% @bandMark
def W₀Type := type_of% @W₀
def WType := type_of% @W
def blockBandType := type_of% @blockBand
def dyadicBlocksType := type_of% @dyadicBlocks
def primePolynomialType := type_of% @primePolynomial
def primeMinType := type_of% @primeMin
def ν₀Type := type_of% @ν₀
def exceptionalFrequenciesType := type_of% @exceptionalFrequencies

end

end OrdinaryV89.TransferDataSpec
