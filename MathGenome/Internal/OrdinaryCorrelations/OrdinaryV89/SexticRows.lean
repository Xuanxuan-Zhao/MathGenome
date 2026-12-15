import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdeals
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCompleted
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticRows

open LocalUniformity.Eisenstein
open LocalUniformity.Eisenstein.CompletedSpec
open scoped ContDiff

open private elementsInDisk elementsInDisk_finite
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

noncomputable section

/-- The fixed residue character times the sextic twist at a nonzero element. -/
def psi : Spec.psiType := ZCompleted.psi

/-- The coefficient of a good cube factor, before division by its norm. -/
def weight : Spec.weightType := fun D ξ k f b =>
  star (angular (SexticIdeals.idealElement b.val)) ^ 3 * psi D ξ k f b ^ 3

def pSummand {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f : GoodIdeal S) {I : CompactRatios}
    (V : Test I) (Y : PositiveScale) (n : SquarefreeGoodIdeal S) : ℂ :=
  let qn : ℝ := idealNorm n.val.val
  CoeffSpec.aValue n.val.val * psi D ξ k f n.val * V.val (qn / Y.val) /
    (Real.sqrt qn : ℂ)

/-- The row with only good squarefree ideals in the sum. -/
def P : Spec.pType := fun {_ _} D ξ k f {_} V Y => ∑' n, pSummand D ξ k f V Y n

/-- The completed row includes all good cube factors. -/
def T : Spec.tType := ZCompleted.T

def RowIndex : Spec.rowIndexType := Spec.rowIndexValue

def CoefficientBound : Spec.coefficientBoundType := Spec.coefficientBoundValue

def TestBound : Spec.testBoundType := Spec.testBoundValue

def sigma : Spec.sigmaType := Spec.sigmaValue

def x : Spec.xType := Spec.xValue

def InRange : Spec.rangeType := Spec.rangeValue

/-- The bilinear pairing with the common test and the row coefficients. -/
def rowPairing : Spec.rowPairingType :=
  fun {_ _} D ξ f {_} V Y H c => ∑' k : RowIndex H, c k * P D ξ k.val f V Y

theorem psi_on_representative {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (k : NonzeroElement) (f n : GoodIdeal S)
    (v : FixedSpec.PrimaryResidues D.modulus D.three_dvd)
    (hv : FixedSpec.Represents n.val v) :
    psi D ξ k f n =
      ξ (Additive.ofMul v) * sexticSymbol n.val (k.val * normalizedGenerator f.val ^ 4) :=
  ZCompleted.psiValue_of_represents D ξ k f n v hv

theorem t_eq_double_sum {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (k : NonzeroElement) (f : GoodIdeal S)
    {I : CompactRatios} (V : Test I) (Y : PositiveScale) :
    T D ξ k f V Y =
      ∑' p : SquarefreeGoodIdeal S × GoodIdeal S,
        let qn : ℝ := idealNorm p.1.val.val
        let qb : ℝ := idealNorm p.2.val
        CoeffSpec.aValue p.1.val.val * psi D ξ k f p.1.val * weight D ξ k f p.2 *
          V.val (qn * qb ^ 3 / Y.val) / ((Real.sqrt qn * qb : ℝ) : ℂ) := by
  unfold T ZCompleted.T ZCompleted.T_conditional CompletedSpec.tValue
  congr 1
  funext p
  dsimp [CompletedSpec.coefficientValue, weight, SexticIdeals.idealElement,
    SexticIdeals.Spec.idealElementValue, psi, ZCompleted.psi, ZCompleted.psi_conditional]
  ac_rfl

instance rowIndexFinite (H : ℝ) : Finite (RowIndex H) :=
  haveI := (elementsInDisk_finite (Real.sqrt H)).to_subtype
  Finite.of_injective
    (fun k : RowIndex H =>
      (⟨k.val.val, Real.le_sqrt_of_sq_le k.property.2⟩ : elementsInDisk (Real.sqrt H)))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun a : elementsInDisk (Real.sqrt H) => a.val) h)))

theorem pSummand_finite_support {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (k : NonzeroElement) (f : GoodIdeal S)
    {I : CompactRatios} (V : Test I) (Y : PositiveScale) :
    (Function.support (pSummand D ξ k f V Y)).Finite := by
  have hFinite := (ZCount.ideals_up_to_finite (I.upper * Y.val)).preimage
    (f := fun n : SquarefreeGoodIdeal S => n.val.val)
    (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
  apply hFinite.subset
  intro n hn
  have hV : V.val ((idealNorm n.val.val : ℝ) / Y.val) ≠ 0 := by
    intro h
    exact hn (by simp [pSummand, h])
  exact (div_le_iff₀ Y.property).1 (V.property.2 hV).2

theorem testBound_iff_iteratedDeriv {I : CompactRatios} (V : Test I) :
    TestBound V ↔ ∀ j : ℕ, j ≤ 40 → ∀ t : ℝ, ‖iteratedDeriv j V.val t‖ ≤ 1 := by
  change HasCjBound 40 Set.univ V.val 1 ↔ _
  constructor
  · intro h j hj t
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (h t (Set.mem_univ t)).2 j hj
  · intro h t _
    refine ⟨V.property.1.contDiffAt.of_le (by simp), fun j hj => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact h j hj t

end

end OrdinaryV89.SexticRows
