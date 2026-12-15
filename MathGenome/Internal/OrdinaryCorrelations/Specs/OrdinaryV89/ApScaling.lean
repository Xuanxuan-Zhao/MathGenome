import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCuspScale

namespace OrdinaryV89.ApScalingSpec

open LocalUniformity.Eisenstein
open LocalUniformity.Eisenstein.KubSpec
open Matrix

noncomputable section
open Classical

abbrev ResidueRow := Fin 2 → Residue

def reduceRow (v : Row) : ResidueRow := fun i => reduce (v i)

/-- Reduction from the fourth power of the ramified prime to its first power. -/
def modRamified : Residue →+* Integer ⧸ principal ramifiedInteger :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (dvd_pow_self ramifiedInteger (by decide : (4 : ℕ) ≠ 0)))

def PrimitiveResidue (v : ResidueRow) : Prop :=
  modRamified (v 0) ≠ 0 ∨ modRamified (v 1) ≠ 0

def IsLift (v : ResidueRow) (w : Row) : Prop :=
  Primitive w ∧ reduceRow w = v

def lift (v : ResidueRow) : Row :=
  Classical.epsilon (IsLift v)

def act (v : ResidueRow) (A : Group) : ResidueRow :=
  v ᵥ* (SpecialLinearGroup.map reduce A).val

def scale (β : Integer) (v : ResidueRow) : ResidueRow :=
  fun i => reduce β * v i

def rowRatio (v : ResidueRow) (A : Group) : ℂ := ratio (lift v) A

/-- For an unramified entry this is its unit factor, hence its unit modulo three. -/
def unitPart (x : Integer) : Integerˣ :=
  Classical.epsilon fun u : Integerˣ => ∃ c : Integer, IsPrimary c ∧ x = (u : Integer) * c

def rowUnit (v : Row) : Integerˣ :=
  if ramifiedInteger ∣ v 0 then unitPart (v 1) else unitPart (v 0)

def E (β : Integer) (v : ResidueRow) : ℂ :=
  cubicSymbol (primaryIdeal β) (rowUnit (lift v) : Integer)

def signedSwap : Group :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

def liftStatement : Prop :=
  ∀ v : ResidueRow, PrimitiveResidue v ↔ ∃ w : Row, IsLift v w

def unitPartStatement : Prop :=
  ∀ x : Integer, ¬ ramifiedInteger ∣ x →
    ∀ u : Integerˣ, (3 : Integer) ∣ x - (u : Integer) ↔ unitPart x = u

def ratioStatement : Prop :=
  ∀ (v : ResidueRow) (w : Row) (A : Group), IsLift v w → rowRatio v A = ratio w A

def twistStatement : Prop :=
  ∀ (β : Integer) (v : ResidueRow) (w : Row), IsLift v w →
    E β v = cubicSymbol (primaryIdeal β) (rowUnit w : Integer)

def actionStatement : Prop :=
  ∀ (v : ResidueRow) (A : Group), PrimitiveResidue v → PrimitiveResidue (act v A)

def scaleStatement : Prop :=
  ∀ (β : Integer) (v : ResidueRow), IsPrimary β → PrimitiveResidue v →
    PrimitiveResidue (scale β v)

def ScalingAt (β : Integer) (v : ResidueRow) (A : Group) : Prop :=
  rowRatio (scale β v) A / rowRatio v A = E β v / E β (act v A)

def ratioScalingStatement : Prop :=
  ∀ (β : Integer) (v : ResidueRow) (A : Group), IsPrimary β → PrimitiveResidue v →
    ScalingAt β v A

def swapStatement : Prop :=
  ∀ (β : Integer) (v : ResidueRow), IsPrimary β → PrimitiveResidue v →
    ScalingAt β v signedSwap ∧
    ((modRamified (v 0) = 0 ∨ modRamified (v 1) = 0) →
      rowRatio (scale β v) signedSwap = 1 ∧ rowRatio v signedSwap = 1 ∧
      E β v = E β (act v signedSwap))

def shearStatement : Prop :=
  ∀ (β t : Integer) (v : ResidueRow), IsPrimary β → PrimitiveResidue v →
    ScalingAt β v (upperShear t) ∧
    ((modRamified (v 0) ≠ 0 ∨ v 0 = 0) →
      rowRatio (scale β v) (upperShear t) = 1 ∧ rowRatio v (upperShear t) = 1 ∧
      E β v = E β (act v (upperShear t)))

def primaryIndicatorStatement : Prop :=
  ∀ (β : Integer) (v : Row) (g : Group), IsPrimary β → Primitive v →
    IsPrimary (rowMul v g⁻¹ 0) → E β (act (reduceRow v) g⁻¹) = 1

def correction (v : Row) : ℂ := W v / J v

def correctionZeroStatement : Prop :=
  ∀ (u : Integerˣ) (c D : Integer), IsPrimary c → Primitive (ZCuspScaleSpec.row u 0 c D) →
    correction (ZCuspScaleSpec.row u 0 c D) = 1

def correctionFormulaStatement : Prop :=
  ∀ (u : Integerˣ) (k : ℕ) (c D : Integer), 0 < k → IsPrimary c →
    Primitive (ZCuspScaleSpec.row u k c D) →
    ∃ (s : Integerˣ) (d : Integer), IsPrimary d ∧ D = (s : Integer) * d ∧
      correction (ZCuspScaleSpec.row u k c D) =
        cubicSymbol (primaryIdeal d) ((u : Integer) * ramifiedInteger ^ k) /
          cubicSymbol (primaryIdeal c) (s : Integer)

def correctionScalingStatement : Prop :=
  ∀ (u : Integerˣ) (k : ℕ) (c D β c₁ D₁ : Integer),
    0 < k → IsPrimary c → IsPrimary β → IsPrimary c₁ →
    Primitive (ZCuspScaleSpec.row u k c D) → Primitive (ZCuspScaleSpec.row u k c₁ D₁) →
    reduce c₁ = reduce (β * c) → reduce D₁ = reduce (β * D) →
    correction (ZCuspScaleSpec.row u k c₁ D₁) =
      (cubicSymbol (primaryIdeal β) ((u : Integer) * ramifiedInteger ^ k) /
        E β (reduceRow (ZCuspScaleSpec.row u k c D))) *
      correction (ZCuspScaleSpec.row u k c D)

/-- For fixed unit and valuation, the cusp factor depends only on the two reduced coordinates. -/
def cuspResidueStatement : Prop := ZCuspScaleSpec.residueStatement

/-- At valuations at least four, only the valuation modulo three matters. -/
def cuspPeriodicStatement : Prop := ZCuspScaleSpec.periodicStatement

/-- A scaled residue row admits a primitive lift with prescribed first coordinate. -/
def cuspScaledLiftStatement : Prop := ZCuspScaleSpec.scaledLiftStatement

/-- The local cusp scaling identity holds for every primitive lift of the scaled data. -/
def cuspScalingStatement : Prop := ZCuspScaleSpec.scalingStatement

end

end OrdinaryV89.ApScalingSpec
