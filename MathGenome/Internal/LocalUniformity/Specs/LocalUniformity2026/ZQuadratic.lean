import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.QuadraticFormula
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSymbols

namespace LocalUniformity.Eisenstein.QuadraticGaussSpec

open scoped BigOperators
noncomputable section

/-- The normalized Gauss sum of the quadratic symbol at the chosen generator. -/
def quadraticGauss (I : NonzeroIdeal) : ℂ :=
  (Real.sqrt (idealNorm I : ℝ) : ℂ)⁻¹ *
    ∑ᶠ x : Integer ⧸ I.val, quadraticSymbol I (Quotient.out x) * residuePhase I x

def oddIdeal (I : NonzeroIdeal) : Prop := I.val ⊔ principal 2 = ⊤

/-- A finite set of distinct odd prime ideals whose product is (I). -/
def OddPrimeFactors (I : NonzeroIdeal) (s : Finset NonzeroIdeal) : Prop :=
  (∀ P ∈ s, P.val.IsPrime ∧ oddIdeal P) ∧ I.val = ∏ P ∈ s, P.val

def primeStatement : Prop :=
  ∀ P : NonzeroIdeal, P.val.IsPrime → oddIdeal P →
    QuadraticSpec.gammaValue (normalizedGenerator P) = quadraticGauss P

def primeSquareStatement : Prop :=
  ∀ P : NonzeroIdeal, P.val.IsPrime → oddIdeal P →
    QuadraticSpec.gammaValue (normalizedGenerator P) ^ 2 = quadraticSymbol P (-1)

def productStatement : Prop :=
  ∀ (I : NonzeroIdeal) (s : Finset NonzeroIdeal), OddPrimeFactors I s →
    QuadraticSpec.gammaValue (normalizedGenerator I) =
      ∏ P ∈ s, quadraticSymbol P (∏ Q ∈ s.erase P, normalizedGenerator Q) *
        QuadraticSpec.gammaValue (normalizedGenerator P)

def gaussStatement : Prop :=
  ∀ (I : NonzeroIdeal) (s : Finset NonzeroIdeal), OddPrimeFactors I s →
    QuadraticSpec.gammaValue (normalizedGenerator I) = quadraticGauss I

def sexticGaussStatement : Prop :=
  ∀ (I : NonzeroIdeal) (s : Finset NonzeroIdeal) (moduli : Finset (Ideal Integer))
    (S : Set (Ideal Integer)), OddPrimeFactors I s → ValidExclusions moduli S →
    IsGood S I.val → QuadraticSpec.gammaValue (normalizedGenerator I) = normalizedGaussSum I 3

def reciprocityStatement : Prop :=
  ∀ B C : NonzeroIdeal, oddIdeal B → oddIdeal C → B.val ⊔ C.val = ⊤ →
    quadraticSymbol B (normalizedGenerator C) * quadraticSymbol C (normalizedGenerator B) =
      QuadraticSpec.reciprocityValue (normalizedGenerator B) (normalizedGenerator C)

def supplementaryStatement : Prop :=
  ∀ I : NonzeroIdeal, oddIdeal I →
    quadraticSymbol I (-1) = (-1 : ℂ) ^ ((idealNorm I - 1) / 2) ∧
    quadraticSymbol I integralOmega = 1 ∧
    quadraticSymbol I 2 = (-1 : ℂ) ^ ((idealNorm I ^ 2 - 1) / 8)

end
end LocalUniformity.Eisenstein.QuadraticGaussSpec
