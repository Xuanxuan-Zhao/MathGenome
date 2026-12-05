import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Euclidean
import Mathlib.Analysis.Convolution

open MeasureTheory
open AN06.Fourier (Euclidean)

namespace AN06.Convolution

noncomputable section

variable {d : ℕ} {𝕜 : Type} {E : Type*}

/-- Translation by `y` sends `f` to the function `x ↦ f (x - y)`. -/
def translate (y : Euclidean d) (f : Euclidean d → E) : Euclidean d → E :=
  fun x => f (x - y)

variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The Lebesgue convolution with kernel `k`, using the Bochner integral. -/
def convolution [NormedSpace ℝ E] (k : Euclidean d → 𝕜) (f : Euclidean d → E) :
    Euclidean d → E :=
  MeasureTheory.convolution k f (ContinuousLinearMap.lsmul 𝕜 𝕜) volume

/-- Absolute existence of the convolution integral at a point. -/
def convolutionExistsAt (k : Euclidean d → 𝕜) (f : Euclidean d → E)
    (x : Euclidean d) : Prop :=
  MeasureTheory.ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul 𝕜 𝕜) volume

theorem convolution_eq_measureTheory [NormedSpace ℝ E]
    (k : Euclidean d → 𝕜) (f : Euclidean d → E) :
    convolution k f =
      MeasureTheory.convolution k f (ContinuousLinearMap.lsmul 𝕜 𝕜) volume :=
  rfl

theorem convolutionExistsAt_iff_measureTheory (k : Euclidean d → 𝕜) (f : Euclidean d → E)
    (x : Euclidean d) :
    convolutionExistsAt k f x ↔
      MeasureTheory.ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul 𝕜 𝕜) volume :=
  Iff.rfl

end

end AN06.Convolution
