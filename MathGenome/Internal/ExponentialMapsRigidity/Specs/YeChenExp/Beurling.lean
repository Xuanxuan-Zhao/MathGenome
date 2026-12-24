import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Asymptotics.Defs

noncomputable section

open MeasureTheory Filter
open scoped ENNReal ContDiff ComplexInnerProductSpace FourierTransform

namespace Specs.YeChenExp.Beurling

/-- Square-integrable complex functions for the planar area. -/
abbrev L2 := Lp ℂ 2 Base.planeArea

/-- The quotient of the two Wirtinger symbols in the real orthonormal basis
`1, I`, with value one at the origin. -/
def symbol (ξ : ℂ) : ℂ :=
  if ξ = 0 then 1 else star ξ / ξ

theorem symbol_norm (ξ : ℂ) : ‖symbol ξ‖ = 1 := by
  by_cases h : ξ = 0
  · simp [symbol, h]
  · simp [symbol, h]

theorem symbol_measurable : Measurable symbol := by
  unfold symbol
  exact measurable_const.piecewise (measurableSet_singleton 0)
    (Complex.continuous_conj.measurable.div measurable_id)

theorem symbol_mul_memLp (f : L2) : MemLp (fun ξ => symbol ξ * f ξ) 2 Base.planeArea :=
  (Lp.memLp f).of_le_mul
    (symbol_measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun ξ => by rw [norm_mul, symbol_norm])

/-- The Fourier multiplier, conjugated back to the spatial plane by Plancherel. -/
def S (f : L2) : L2 :=
  𝓕⁻ ((symbol_mul_memLp (𝓕 f)).toLp _)

abbrev symbol_type := ℂ → ℂ
abbrev S_type := L2 → L2

def linear_isometry_type : Prop :=
  ∃ T : L2 →ₗᵢ[ℂ] L2, ∀ f, T f = S f

/-- Translation on the actual plane, acting on equivalence classes. -/
def translate (a : ℂ) (f : L2) : L2 :=
  Lp.compMeasurePreserving (fun z => z + a) (measurePreserving_add_right Base.planeArea a) f

def commute_translate_type : Prop :=
  ∀ (a : ℂ) (f : L2), S (translate a f) = translate a (S f)

def dz (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  WeakData.wirtinger ((fderiv ℝ v z) 1) ((fderiv ℝ v z) Complex.I)

def dbar (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  WeakData.wirtingerBar ((fderiv ℝ v z) 1) ((fderiv ℝ v z) Complex.I)

def compact_support_type : Prop :=
  ∀ (v : ℂ → ℂ), ContDiff ℝ ∞ v → HasCompactSupport v →
    ∃ (h : MemLp (dz v) 2 Base.planeArea) (hbar : MemLp (dbar v) 2 Base.planeArea),
      h.toLp (dz v) = S (hbar.toLp (dbar v))

def decay_type : Prop :=
  ∀ (v : ℂ → ℂ), ContDiff ℝ ∞ v →
    Asymptotics.IsBigO (Bornology.cobounded ℂ) v (fun z => ‖z‖⁻¹) →
    ∀ (h : MemLp (dz v) 2 Base.planeArea) (hbar : MemLp (dbar v) 2 Base.planeArea),
      h.toLp (dz v) = S (hbar.toLp (dbar v))

end Specs.YeChenExp.Beurling
