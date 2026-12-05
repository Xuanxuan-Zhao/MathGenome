import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace AN06.Wavelets

/-- Complex-valued Lebesgue square-integrable functions on the real line, modulo a.e. equality. -/
abbrev L2 := Lp ℂ 2 (volume : Measure ℝ)

namespace Specs

/-- The change of variable in a normalized dyadic translate. -/
def dyadicAffine (j k : ℤ) (x : ℝ) : ℝ := (2 : ℝ) ^ j * x - k

theorem dyadicAffine_measurePreserving (j k : ℤ) :
    MeasurePreserving (dyadicAffine j k) volume
      (ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹) • volume) := by
  have ha : 0 < (2 : ℝ) ^ j := zpow_pos (by norm_num) _
  have hmul : MeasurePreserving ((2 : ℝ) ^ j * ·) (volume : Measure ℝ)
      (ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹) • volume) :=
    ⟨measurable_const_mul _, by
      rw [Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha)]⟩
  exact ((measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)).smul_measure _).comp hmul

/-- The normalized affine formula evaluated on a representative. -/
def dyadicTranslateFun (j k : ℤ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((2 : ℝ) ^ ((j : ℝ) / 2)) • f (dyadicAffine j k x)

private theorem dyadicTranslate_memLp (j k : ℤ) (u : L2) :
    MemLp (dyadicTranslateFun j k u) 2 volume := by
  have hu := (Lp.memLp u).smul_measure
    (c := ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹)) ENNReal.ofReal_ne_top
  exact (hu.comp_measurePreserving (dyadicAffine_measurePreserving j k)).const_smul ((2 : ℝ) ^ ((j : ℝ) / 2))

def dyadicTranslateType := ℤ → ℤ → L2 → L2

/-- The L² class of the normalized dyadic translate. -/
def dyadicTranslate (j k : ℤ) (u : L2) : L2 :=
  (dyadicTranslate_memLp j k u).toLp (dyadicTranslateFun j k u)

def dyadicTranslateAE : Prop :=
  ∀ (j k : ℤ) (u : L2) (f : ℝ → ℂ), (u : ℝ → ℂ) =ᵐ[volume] f →
    (dyadicTranslate j k u : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ => ((2 : ℝ) ^ ((j : ℝ) / 2)) • f ((2 : ℝ) ^ j * x - k)

def dyadicTranslateIsometry : Prop :=
  ∀ j k : ℤ, Isometry (dyadicTranslate j k)

def translateBasisType := Submodule ℂ L2 → L2 → Prop

/-- The integer translates of the function give a Hilbert basis of the specified subspace. -/
def IsTranslateBasis (W : Submodule ℂ L2) (u : L2) : Prop :=
  ∃ b : HilbertBasis ℤ ℂ W, ∀ k : ℤ, ((b k : W) : L2) = dyadicTranslate 0 k u

def multiresolutionType := (ℤ → Submodule ℂ L2) → L2 → Prop

/-- The axioms for an orthonormal multiresolution with scaling function φ. -/
structure IsMultiresolution (V : ℤ → Submodule ℂ L2) (φ : L2) : Prop where
  isClosed : ∀ j : ℤ, IsClosed (V j : Set L2)
  monotone : Monotone V
  dense_union : Dense (⋃ j : ℤ, (V j : Set L2))
  iInf_eq_bot : (⨅ j : ℤ, V j) = ⊥
  dilation : ∀ j : ℤ, dyadicTranslate j 0 '' (V 0 : Set L2) = (V j : Set L2)
  scaling_basis : IsTranslateBasis (V 0) φ

def multiresolution := IsMultiresolution

def detailSpaceType := (ℤ → Submodule ℂ L2) → ℤ → Submodule ℂ L2

/-- The orthogonal detail subspace at scale j. -/
def detailSpace (V : ℤ → Submodule ℂ L2) (j : ℤ) : Submodule ℂ L2 :=
  V (j + 1) ⊓ (V j)ᗮ

def waveletType := (ℤ → Submodule ℂ L2) → L2 → Prop

/-- The integer translates of the wavelet give a Hilbert basis of the scale-zero detail. -/
def IsWavelet (V : ℤ → Submodule ℂ L2) (u : L2) : Prop :=
  IsTranslateBasis (detailSpace V 0) u

end Specs
end AN06.Wavelets
