import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApScaling

namespace ShiftLimits.Classical.ScalingSpec

open LocalUniformity.Eisenstein LocalUniformity.Eisenstein.KubSpec
open OrdinaryV89.ApScalingSpec
open Matrix

-- The row modulus, unit convention, and weights are shared with Appendix K.
def primitiveLift : Prop := liftStatement
def unitModuloThree : Prop := unitPartStatement
def ratioOnLift : Prop := ratioStatement
def twistOnLift : Prop := twistStatement
def primitiveAction : Prop := actionStatement
def primitiveScale : Prop := scaleStatement

/-- The two rows are lifted independently from their respective residue classes. -/
def independentLifts : Prop :=
  ∀ (β : Integer) (v : ResidueRow), IsPrimary β → PrimitiveResidue v →
    ∃ w z : Row, IsLift v w ∧ IsLift (scale β v) z

def ratioScaling : Prop :=
  ∀ (β : Integer) (v : ResidueRow) (A : Group), IsPrimary β → PrimitiveResidue v →
    rowRatio (scale β v) A / rowRatio v A = E β v / E β (act v A)

def ratioProduct : Prop :=
  ∀ (v : ResidueRow) (A B : Group), PrimitiveResidue v →
    rowRatio v (A * B) = rowRatio v A * rowRatio (act v A) B

def signedInterchange : Prop := swapStatement
def shear : Prop := OrdinaryV89.ApScalingSpec.shearStatement

def interchangeUnitFormula : Prop :=
  ∀ (v : Row) (u s : Integerˣ) (c d : Integer), Primitive v →
    IsPrimary c → IsPrimary d → v 0 = (u : Integer) * c → v 1 = (s : Integer) * d →
    rowRatio (reduceRow v) signedSwap =
      cubicSymbol (primaryIdeal d) (u : Integer) / cubicSymbol (primaryIdeal c) (s : Integer)

def shearTwistModuloThree : Prop :=
  ∀ (β t : Integer) (v : Row), Primitive v → (3 : Integer) ∣ v 0 →
    E β (reduceRow v) = E β (act (reduceRow v) (upperShear t))

def twistOnPrimarySupport : Prop := primaryIndicatorStatement

def correctionAtZero : Prop := correctionZeroStatement

def twistAtZero : Prop :=
  ∀ (β : Integer) (u : Integerˣ) (c D : Integer), IsPrimary c →
    Primitive (ZCuspScaleSpec.row u 0 c D) →
    E β (reduceRow (ZCuspScaleSpec.row u 0 c D)) = cubicSymbol (primaryIdeal β) (u : Integer)

def correctionAtPositiveValuation : Prop := correctionFormulaStatement
def correctionScaling : Prop := correctionScalingStatement

def cuspResidue : Prop := cuspResidueStatement
def cuspPeriod : Prop := cuspPeriodicStatement
def cuspScaledLift : Prop := cuspScaledLiftStatement

/-- Appendix K (K.2), for every primitive lift of the scaled local data. -/
def cuspScaling : Prop :=
  ∀ (g : Group) (ν : ZCuspScaleSpec.Character) (u : Integerˣ) (k : ℕ)
    (c D β : Integer) (hβ : IsPrimary β) (c₁ D₁ : Integer),
    IsPrimary c → IsPrimary c₁ →
    Primitive (ZCuspScaleSpec.row u k c D) → Primitive (ZCuspScaleSpec.row u k c₁ D₁) →
    reduce c₁ = reduce (β * c) → reduce D₁ = reduce (β * D) →
    ZCuspScaleSpec.cuspFactor g ν (ZCuspScaleSpec.row u k c₁ D₁) =
      (ν (ZCuspScaleSpec.primaryResidue β hβ) : ℂ) *
        cubicSymbol (primaryIdeal β) ((u : Integer) * ramifiedInteger ^ k) *
        ZCuspScaleSpec.cuspFactor g ν (ZCuspScaleSpec.row u k c D)

end ShiftLimits.Classical.ScalingSpec
