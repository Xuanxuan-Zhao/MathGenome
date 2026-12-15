import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRows

namespace OrdinaryV89.SexticRowInversion.Spec

open LocalUniformity.Eisenstein CompletedSpec
open SexticRows.Spec

noncomputable section

/-- The maximum gives a positive denominator already in the independent Specs.
Every nonzero ideal has norm at least one, so the scale is Y / q_b³. -/
def shiftedScale (Y : PositiveScale) (b : NonzeroIdeal) : PositiveScale :=
  ⟨Y.val / (max 1 (idealNorm b : ℝ)) ^ 3,
    div_pos Y.property (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _)⟩

def cubeCoefficient {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f b : GoodIdeal S) : ℂ :=
  weightValue D ξ k f b / (idealNorm b.val : ℂ)

def weightNormStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f : SquarefreeGoodIdeal S) (b : GoodIdeal S),
    ‖weightValue D ξ k f.val b‖ ≤ 1

def weightOneStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f : SquarefreeGoodIdeal S) (b : GoodIdeal S),
    b.val.val = ⊤ → weightValue D ξ k f.val b = 1

def weightMulStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f : SquarefreeGoodIdeal S) (b c j : GoodIdeal S),
    j.val.val = b.val.val * c.val.val →
      weightValue D ξ k f.val j = weightValue D ξ k f.val b * weightValue D ξ k f.val c

def completedRowStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f : SquarefreeGoodIdeal S) {I : CompactRatios} (V : Test I) (Y : PositiveScale),
    SexticRows.Spec.tValue D ξ k f.val V Y =
      ∑' b : GoodIdeal S, cubeCoefficient D ξ k f.val b *
        pValue D ξ k f.val V (shiftedScale Y b.val)

def inversionStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f : SquarefreeGoodIdeal S) {I : CompactRatios} (V : Test I) (Y : PositiveScale),
    pValue D ξ k f.val V Y =
      ∑' b : GoodIdeal S, (idealMobius b.val : ℂ) * cubeCoefficient D ξ k f.val b *
        SexticRows.Spec.tValue D ξ k f.val V (shiftedScale Y b.val)

def finiteSupportStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f : SquarefreeGoodIdeal S) {I : CompactRatios} (V : Test I) (Y : PositiveScale),
    (Function.support fun b : GoodIdeal S => cubeCoefficient D ξ k f.val b *
      pValue D ξ k f.val V (shiftedScale Y b.val)).Finite ∧
    (Function.support fun b : GoodIdeal S =>
      (idealMobius b.val : ℂ) * cubeCoefficient D ξ k f.val b *
        SexticRows.Spec.tValue D ξ k f.val V (shiftedScale Y b.val)).Finite

end

end OrdinaryV89.SexticRowInversion.Spec
