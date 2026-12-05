import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.MeyerMasks
import Mathlib.Analysis.Fourier.LpSpace
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.MultiresolutionData

/-! The one-dimensional Meyer construction in AN06-D04-11. -/

open MeasureTheory
open scoped ContDiff FourierTransform Topology

namespace FourierAN06.Meyer.Spec

open AN06.Wavelets.Specs

/-- The scaling function and wavelet realize the two Meyer frequency symbols. -/
structure LineFunctions (φ ψ : SchwartzMap ℝ ℂ) : Prop where
  scaling_real : ∀ x, (φ x).im = 0
  wavelet_real : ∀ x, (ψ x).im = 0
  scaling_fourier : (𝓕 φ : SchwartzMap ℝ ℂ).toFun = scalingSymbolValue
  wavelet_fourier : (𝓕 ψ : SchwartzMap ℝ ℂ).toFun = waveletSymbolValue
  scaling_frequency_compact : HasCompactSupport (𝓕 φ : SchwartzMap ℝ ℂ).toFun
  wavelet_frequency_compact : HasCompactSupport (𝓕 ψ : SchwartzMap ℝ ℂ).toFun
  wavelet_frequency_gap : (𝓕 ψ : SchwartzMap ℝ ℂ).toFun =ᶠ[𝓝 0] 0

/-- The spaces and bases in the real-line part of the Meyer theorem. -/
structure LineMultiresolution (φ ψ : SchwartzMap ℝ ℂ)
    (V : ℤ → Submodule ℂ AN06.Wavelets.L2) : Prop where
  functions : LineFunctions φ ψ
  closed_levels : ∀ j, IsClosed (V j : Set AN06.Wavelets.L2)
  increasing : Monotone V
  dense_union : Dense (⋃ j : ℤ, (V j : Set AN06.Wavelets.L2))
  zero_intersection : (⨅ j : ℤ, V j) = ⊥
  scaling_basis : ∀ j, ∃ B : HilbertBasis ℤ ℂ (V j),
    ∀ k, (B k : AN06.Wavelets.L2) = dyadicTranslate j k (φ.toLp 2)
  detail_basis : ∀ j, ∃ B : HilbertBasis ℤ ℂ (detailSpace V j),
    ∀ k, (B k : AN06.Wavelets.L2) = dyadicTranslate j k (ψ.toLp 2)

def existsLineFunctions : Prop :=
  ∃ φ ψ : SchwartzMap ℝ ℂ, LineFunctions φ ψ

def existsLineMultiresolution : Prop :=
  ∃ (φ ψ : SchwartzMap ℝ ℂ) (V : ℤ → Submodule ℂ AN06.Wavelets.L2),
    LineMultiresolution φ ψ V

end FourierAN06.Meyer.Spec
