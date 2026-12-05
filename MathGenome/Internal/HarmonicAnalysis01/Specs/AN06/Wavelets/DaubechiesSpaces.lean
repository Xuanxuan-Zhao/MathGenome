import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.MultiresolutionData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.DaubechiesOrthonormal

/-! The closed spaces and strong projection limits for the four-coefficient scaling function. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Specs.AN06.Wavelets.Daubechies

open _root_.AN06.Wavelets (L2)

def lowPassCoefficient (k : Fin 4) : ℝ :=
  ![(1 + Real.sqrt 3) / 8, (3 + Real.sqrt 3) / 8,
    (3 - Real.sqrt 3) / 8, (1 - Real.sqrt 3) / 8] k

def lowPassCoefficientType := Fin 4 → ℝ

def scalingL2 (φ : ℝ → ℝ) (h : IsScalingFunction φ) : L2 :=
  integerTranslate φ h 0

def scalingL2Type := ∀ φ : ℝ → ℝ, IsScalingFunction φ → L2

/-- The closure of the span of the normalized translates at level (j). -/
def scalingSpace (φ : ℝ → ℝ) (h : IsScalingFunction φ) (j : ℤ) : Submodule ℂ L2 :=
  (Submodule.span ℂ (Set.range fun k : ℤ =>
    _root_.AN06.Wavelets.Specs.dyadicTranslate j k (scalingL2 φ h))).topologicalClosure

def scalingSpaceType := ∀ φ : ℝ → ℝ, IsScalingFunction φ → ℤ → Submodule ℂ L2

/-- Orthogonal projection in ambient Lebesgue L². -/
def scalingProjection (φ : ℝ → ℝ) (h : IsScalingFunction φ) (j : ℤ) : L2 →L[ℂ] L2 :=
  haveI : CompleteSpace (scalingSpace φ h j) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  (scalingSpace φ h j).starProjection

def scalingProjectionType := ∀ φ : ℝ → ℝ, IsScalingFunction φ → ℤ → L2 →L[ℂ] L2

def spatialRefinementType : Prop :=
  ∀ (φ : ℝ → ℝ), IsScalingFunction φ → ∀ x : ℝ,
    φ x = 2 * ∑ k : Fin 4, lowPassCoefficient k * φ (2 * x - (k : ℕ))

def partitionOfUnityType : Prop :=
  ∀ (φ : ℝ → ℝ), IsScalingFunction φ → ∀ x : ℝ, (∑' k : ℤ, φ (x - k)) = 1

def scalingBasisType : Prop :=
  ∀ (φ : ℝ → ℝ) (h : IsScalingFunction φ) (j : ℤ),
    ∃ b : HilbertBasis ℤ ℂ (scalingSpace φ h j), ∀ k : ℤ,
      ((b k : scalingSpace φ h j) : L2) =
        _root_.AN06.Wavelets.Specs.dyadicTranslate j k (scalingL2 φ h)

def scalingProjectionFineType : Prop :=
  ∀ (φ : ℝ → ℝ) (h : IsScalingFunction φ) (f : L2),
    Tendsto (fun j => scalingProjection φ h j f) atTop (𝓝 f)

def scalingProjectionCoarseType : Prop :=
  ∀ (φ : ℝ → ℝ) (h : IsScalingFunction φ) (f : L2),
    Tendsto (fun j => scalingProjection φ h j f) atBot (𝓝 0)

def scalingMultiresolutionType : Prop :=
  ∀ (φ : ℝ → ℝ) (h : IsScalingFunction φ),
    _root_.AN06.Wavelets.Specs.IsMultiresolution (scalingSpace φ h) (scalingL2 φ h)

end Specs.AN06.Wavelets.Daubechies
