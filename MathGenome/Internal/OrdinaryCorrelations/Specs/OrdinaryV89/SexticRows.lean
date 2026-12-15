import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdeals
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCompleted

namespace OrdinaryV89.SexticRows.Spec

open LocalUniformity.Eisenstein
open LocalUniformity.Eisenstein.CompletedSpec
open scoped ContDiff

noncomputable section

def psiType := CompletedSpec.psiType

def psiValue : psiType := fun D ξ k f n =>
  let v : FixedSpec.PrimaryResidues D.modulus D.three_dvd :=
    Classical.epsilon (FixedSpec.Represents n.val)
  ξ (Additive.ofMul v) * sexticSymbol n.val (k.val * normalizedGenerator f.val ^ 4)

def weightType := CompletedSpec.psiType

def weightValue : weightType := fun D ξ k f b =>
  star (angular (SexticIdeals.Spec.idealElementValue b.val)) ^ 3 * psiValue D ξ k f b ^ 3

def pType := CompletedSpec.tType

def pValue : pType := fun {_} S D ξ k f {_} V Y =>
  ∑' n : SquarefreeGoodIdeal S,
    CoeffSpec.aValue n.val.val * psiValue D ξ k f n.val *
      V.val ((idealNorm n.val.val : ℝ) / Y.val) / (Real.sqrt (idealNorm n.val.val : ℝ) : ℂ)

def tType := CompletedSpec.tType

def tValue : tType := fun {_} S D ξ k f {_} V Y =>
  ∑' p : SquarefreeGoodIdeal S × GoodIdeal S,
    let qn : ℝ := idealNorm p.1.val.val
    let qb : ℝ := idealNorm p.2.val
    CoeffSpec.aValue p.1.val.val * star (angular (SexticIdeals.Spec.idealElementValue p.2.val)) ^ 3 *
      psiValue D ξ k f p.1.val * psiValue D ξ k f p.2 ^ 3 *
      V.val (qn * qb ^ 3 / Y.val) / ((Real.sqrt qn * qb : ℝ) : ℂ)

def rowIndexType := ℝ → Type

def rowIndexValue : rowIndexType := fun H =>
  {k : NonzeroElement // 0 < normSquared (embedding k.val) ∧ normSquared (embedding k.val) ≤ H}

def coefficientBoundType := ∀ H : ℝ, (rowIndexValue H → ℂ) → Prop

def coefficientBoundValue : coefficientBoundType := fun H c =>
  (∑' k : rowIndexValue H, ‖c k‖ ^ 2) ≤ 1

def testBoundType := ∀ {I : CompactRatios}, Test I → Prop

def testBoundValue : testBoundType := fun V => HasCjBound 40 Set.univ V.val 1

def sigmaType := ℝ → ℝ → ℝ

def sigmaValue : sigmaType := fun D R => D / R

def xType := ℝ → ℝ → ℝ → ℝ

def xValue : xType := fun D R F => sigmaValue D R / F

def rangeType := ∀ {S : Set (Ideal Integer)},
  CompactRatios → ℝ → SquarefreeGoodIdeal S → ℝ → ℝ → ℝ → ℝ → Prop

/-- The comparability bounds and the upper bound constant for H are fixed across rows and scales. -/
def rangeValue : rangeType := fun ratios hUpper f D R F H =>
  2 ≤ D ∧ 1 ≤ R ∧ 1 ≤ F ∧
  ratios.lower * F ≤ (idealNorm f.val.val : ℝ) ∧
  (idealNorm f.val.val : ℝ) ≤ ratios.upper * F ∧
  0 < hUpper ∧ 1 ≤ H ∧ H ≤ hUpper * (D / R ^ 2)

def rowPairingType :=
  ∀ {moduli S} (D : ResidueData moduli S), ResidueCharacter D →
    GoodIdeal S → ∀ {I}, Test I → PositiveScale → ∀ H : ℝ, (rowIndexValue H → ℂ) → ℂ

def rowPairingValue : rowPairingType := fun {_ _} D ξ f {_} V Y H c =>
  ∑' k : rowIndexValue H, c k * pValue D ξ k.val f V Y

end

end OrdinaryV89.SexticRows.Spec
