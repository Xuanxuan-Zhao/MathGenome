import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import Mathlib.Analysis.Convolution

/-!
Translation and convolution on the chapter's Euclidean space with Lebesgue
measure. The pointwise integral and its absolute existence have separate
definitions. Scalar multiplication is ordinary multiplication for real or
complex functions over their own field.
-/

open MeasureTheory
open Specs.AN06.Fourier (Euclidean)

namespace Specs.AN06.Convolution

universe u

noncomputable section

def translateType : Type (u + 1) :=
  ∀ {d : ℕ} {E : Type u}, Euclidean d → (Euclidean d → E) → Euclidean d → E

def translate : translateType.{u} := fun y f x => f (x - y)

def convolutionType : Type (u + 1) :=
  ∀ {d : ℕ} {𝕜 : Type} {E : Type u} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E],
    (Euclidean d → 𝕜) → (Euclidean d → E) → Euclidean d → E

def convolution : convolutionType.{u} := fun k f x =>
  ∫ y, k y • f (x - y) ∂volume

def convolutionExistsAtType : Type (u + 1) :=
  ∀ {d : ℕ} {𝕜 : Type} {E : Type u} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    (Euclidean d → 𝕜) → (Euclidean d → E) → Euclidean d → Prop

def convolutionExistsAt : convolutionExistsAtType.{u} := fun k f x =>
  Integrable (fun y => k y • f (x - y)) volume

def convolutionEqMeasureTheoryType : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} {E : Type u} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    (k : Euclidean d → 𝕜) (f : Euclidean d → E),
    convolution k f =
      MeasureTheory.convolution k f (ContinuousLinearMap.lsmul 𝕜 𝕜) volume

def convolutionExistsAtIffMeasureTheoryType : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} {E : Type u} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (k : Euclidean d → 𝕜) (f : Euclidean d → E) (x : Euclidean d),
    convolutionExistsAt k f x ↔
      MeasureTheory.ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul 𝕜 𝕜) volume

end

end Specs.AN06.Convolution
