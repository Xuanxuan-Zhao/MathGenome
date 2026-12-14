import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Specdef
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Dil
import Mathlib.Data.Nat.Log

open Filter
open scoped BigOperators

namespace LocalUniformity

/-- Fixed exponents and draw count for the two-prime argument.
The upper exponent of the second band is also the transfer exponent (B). -/
structure TerminalParameters where
  bGraph : ℝ
  C : ℝ
  C₁ : ℝ
  A : ℝ
  b₁ : ℝ
  B₁ : ℝ
  b₂ : ℝ
  B : ℝ
  aStar : ℝ
  sStar : ℕ

namespace TerminalDataSpec

noncomputable section

abbrev parametersType := Type
def parameters := TerminalParameters

/-- The strip parameter used in §10, with the width fixed in Result Z. -/
def rho : ℝ := WidthSpec.rho0 WidthSpec.delta

def G₀ (C : ℝ) : ℝ := 100 * (C + 10)

def K (t : TerminalParameters) : ℝ := 100 * (t.B + G₀ t.C + t.C + 10)

/-- Relations among the fixed choices in (9.4)–(9.6) and the transfer criterion. -/
def IsAdmissible (t : TerminalParameters) : Prop :=
  2 ≤ t.bGraph ∧ 2 ≤ t.C ∧ 2 ≤ t.C₁ ∧
  t.bGraph + 100 * (G₀ t.C + t.C + 10) / rho ≤ t.b₁ ∧
  t.C₁ + 6 < t.A ∧ t.b₁ < t.B₁ ∧ t.B₁ < t.b₂ ∧ t.b₂ < t.B ∧
  t.C + 100 < t.B ∧ 0 < t.aStar ∧ t.aStar < 1 / 10 ∧
  2 ≤ t.sStar ∧ t.aStar * ((t.sStar : ℝ) - 1) > K t + 2

/-- (Y=XL^{O(1)}) and (L^Kll hle L^{O(1)}) along the original scales. -/
def IsTerminalSize {ι : Type*} (F : Filter ι) (t : TerminalParameters)
    (X Y h : ι → ℝ) : Prop :=
  Tendsto X F atTop ∧ SpScaleSpec.IsLogarithmicScale F X Y ∧
    ∃ c E : ℝ, 0 < c ∧ 0 ≤ E ∧
      ∀ᶠ i in F, c * SpScaleSpec.L (X i) ^ K t ≤ h i ∧
        h i ≤ SpScaleSpec.L (X i) ^ E

/-- The §10 scale and weight inputs with fixed exponents chosen before
the varying scales and prime laws. -/
def IsTerminalData {ι : Type*} (F : Filter ι) (t : TerminalParameters)
    (X Y h P : ι → ℝ) (ν : ι → ℕ → ℝ) : Prop :=
  IsAdmissible t ∧ IsTerminalSize F t X Y h ∧
    SpecdefSpec.IsTerminalWeightData F t.aStar t.b₁ t.B₁ t.sStar
      (some (t.b₂, t.B)) X P ν

def band (t : TerminalParameters) (X : ℝ) (j : Fin 2) : Finset ℕ :=
  if j = 0 then SpecdefSpec.logPrimeBand X t.b₁ t.B₁
  else SpecdefSpec.logPrimeBand X t.b₂ t.B

def mass (t : TerminalParameters) (X : ℝ) (j : Fin 2) : ℝ :=
  harmonicMass (band t X j)

def bandMark (t : TerminalParameters) (X : ℝ) (j : Fin 2) : ℕ → ℝ :=
  bandWeight (band t X j)

def W₀ (t : TerminalParameters) (P : ℝ) (ν : ℕ → ℝ) : ℕ → ℝ :=
  SpecdefSpec.initialWeight P ν t.sStar

def W (t : TerminalParameters) (X P : ℝ) (ν : ℕ → ℝ) : ℕ → ℝ :=
  SpecdefSpec.terminalWeight X P ν t.sStar t.b₁ t.B₁ (some (t.b₂, t.B))

def pieceCount (t : TerminalParameters) (X : ℝ) : ℕ :=
  ⌈SpScaleSpec.L X ^ t.C⌉₊

def pieceLength (t : TerminalParameters) (X h : ℝ) : ℝ :=
  h / (pieceCount t X : ℝ)

def IsModulus (t : TerminalParameters) (X : ℝ) (Q : ℕ) : Prop :=
  1 ≤ Q ∧ (Q : ℝ) ≤ SpScaleSpec.L X ^ t.C

/-- The modulus and frequencies are shared across the list of pieces. -/
def IsCommonSpectrum (t : TerminalParameters) (X Y : ℝ) (Q : ℕ)
    (Ω : Finset ℝ) : Prop :=
  IsModulus t X Q ∧ (Ω.card : ℝ) ≤ SpScaleSpec.L X ^ t.C ∧
    ∀ τ ∈ Ω, |τ| ≤ Y ^ t.C₁

def spectrumValue {Q : ℕ} (Ω : Finset ℝ) (c : ZMod Q → ℝ → ℂ)
    (b : ZMod Q) (u : ℝ) : ℂ :=
  ∑ τ ∈ Ω, c b τ * Complex.exp ((τ : ℂ) * Complex.I * (Real.log u : ℂ))

/-- Each piece may have its own coefficients. The bound on the synthesized
function holds on all positive real inputs. -/
def IsPieceSpectrum {Q : ℕ} (Ω : Finset ℝ) (c : ZMod Q → ℝ → ℂ) : Prop :=
  (∀ b τ, τ ∈ Ω → ‖c b τ‖ ≤ 1) ∧
    (∀ b u, 0 < u → ‖spectrumValue Ω c b u‖ ≤ 1)

/-- The positive integers denoted by (d\mid Q^\infty), for positive (Q). -/
def IsSupportedOnModulus (Q d : ℕ) : Prop :=
  0 < d ∧ d.primeFactors ⊆ Q.primeFactors

/-- The part of a positive integer supported on the prime factors of (Q). -/
def modulusPart (Q n : ℕ) : ℕ :=
  ∏ p ∈ Q.primeFactors, p ^ n.factorization p

/-- The same independent draws as for (W_0), retaining a tuple only when
its product is coprime to (Q). The expectation keeps the original law. -/
def coprimeW₀ (t : TerminalParameters) (P : ℝ) (ν : ℕ → ℝ) (Q n : ℕ) : ℝ :=
  weightedAverage (Fintype.piFinset fun _ : Fin t.sStar => SpecdefSpec.dyadicPrimeBand P)
    (fun ps => ∏ i, ν (ps i))
    (fun ps =>
      let e : ℕ := ∏ i, ps i
      if e ∣ n ∧ e.Coprime Q then (e : ℝ) else 0)

def coprimeW (t : TerminalParameters) (X P : ℝ) (ν : ℕ → ℝ) (Q n : ℕ) : ℝ :=
  coprimeW₀ t P ν Q n * bandMark t X 1 n * bandMark t X 0 n

def PrimeCoefficientsBounded (a : ArithmeticSequence) : Prop :=
  ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1

def IsRemainder (t : TerminalParameters) (X : ℝ) (r a : ArithmeticSequence) : Prop :=
  DilSpec.DilationHypotheses t.B X r a

/-- Prime subband in the block ((U,2U]). -/
def blockBand (t : TerminalParameters) (X : ℝ) (j : Fin 2) (U : ℝ) : Finset ℕ :=
  (band t X j).filter fun p => U < (p : ℝ) ∧ (p : ℝ) ≤ 2 * U

/-- The indices (k) of the dyadic blocks ((2^k,2^{k+1}]) meeting the band. -/
def dyadicBlocks (t : TerminalParameters) (X : ℝ) (j : Fin 2) : Finset ℕ :=
  (band t X j).image (fun p => Nat.log 2 (p - 1))

/-- (A_j(1+iv,\chi;U)). -/
def primePolynomial (t : TerminalParameters) (X : ℝ) (j : Fin 2) (U : ℝ)
    (a : ArithmeticSequence) {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (v : ℝ) : ℂ :=
  ∑ p ∈ blockBand t X j U, a p * characterTwist χ (-v) p / (p : ℂ)

def primeMin (t : TerminalParameters) (X : ℝ) : ℝ :=
  SpScaleSpec.L X ^ t.b₁

def ν₀ : ℝ := rho / 8

/-- The height and threshold conditions defining `ℰχ`. The maximum
condition is written as existence of a dyadic block reaching the threshold. -/
def exceptionalFrequencies (t : TerminalParameters) (X Y : ℝ) (a : ArithmeticSequence)
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) : Set ℝ :=
  {v | |v| ≤ Y ^ (t.C₁ + 3) ∧ ∃ k ∈ dyadicBlocks t X 0,
    primeMin t X ^ (-ν₀) ≤ ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a χ v‖}

def cofactorScale (Y U₁ U₂ : ℝ) : ℝ :=
  Y / (U₁ * U₂)

/-- The cofactor interval for (B_{Z,d}), with the lower endpoint open. -/
def cofactorInterval (Z : ℝ) (d : ℕ) : Finset ℕ :=
  (initialSegment ⌊4 * Z / (d : ℝ)⌋₊).filter fun m => Z / (8 * (d : ℝ)) < (m : ℝ)

/-- (B_{Z,d}(v,\chi)), where (Z=Y/(U_1U_2)). -/
def cofactorPolynomial (t : TerminalParameters) (P : ℝ) (ν : ℕ → ℝ)
    (Z : ℝ) (d : ℕ) (r : ArithmeticSequence) {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (v : ℝ) : ℂ :=
  ∑ m ∈ cofactorInterval Z d,
    r m * characterTwist χ (-v) m * (coprimeW₀ t P ν Q m : ℂ) / (m : ℂ)

def memDyadicBlocksStatement : Prop :=
  ∀ (t : TerminalParameters) (X : ℝ) (j : Fin 2) (k : ℕ),
    k ∈ dyadicBlocks t X j ↔ (blockBand t X j ((2 : ℝ) ^ k)).Nonempty

def memCofactorIntervalStatement : Prop :=
  ∀ (Z : ℝ) (d m : ℕ),
    m ∈ cofactorInterval Z d ↔
      0 < m ∧ Z / (8 * (d : ℝ)) < (m : ℝ) ∧ (m : ℝ) ≤ 4 * Z / (d : ℝ)


def rhoType := type_of% @rho
def G₀Type := type_of% @G₀
def KType := type_of% @K
def IsAdmissibleType := type_of% @IsAdmissible
def IsTerminalSizeType.{u} := type_of% @IsTerminalSize.{u}
def IsTerminalDataType.{u} := type_of% @IsTerminalData.{u}
def bandType := type_of% @band
def massType := type_of% @mass
def bandMarkType := type_of% @bandMark
def W₀Type := type_of% @W₀
def WType := type_of% @W
def pieceCountType := type_of% @pieceCount
def pieceLengthType := type_of% @pieceLength
def IsModulusType := type_of% @IsModulus
def IsCommonSpectrumType := type_of% @IsCommonSpectrum
def spectrumValueType := type_of% @spectrumValue
def IsPieceSpectrumType := type_of% @IsPieceSpectrum
def IsSupportedOnModulusType := type_of% @IsSupportedOnModulus
def modulusPartType := type_of% @modulusPart
def coprimeW₀Type := type_of% @coprimeW₀
def coprimeWType := type_of% @coprimeW
def PrimeCoefficientsBoundedType := type_of% @PrimeCoefficientsBounded
def IsRemainderType := type_of% @IsRemainder
def blockBandType := type_of% @blockBand
def dyadicBlocksType := type_of% @dyadicBlocks
def primePolynomialType := type_of% @primePolynomial
def primeMinType := type_of% @primeMin
def ν₀Type := type_of% @ν₀
def exceptionalFrequenciesType := type_of% @exceptionalFrequencies
def cofactorScaleType := type_of% @cofactorScale
def cofactorIntervalType := type_of% @cofactorInterval
def cofactorPolynomialType := type_of% @cofactorPolynomial

end

end TerminalDataSpec
end LocalUniformity
