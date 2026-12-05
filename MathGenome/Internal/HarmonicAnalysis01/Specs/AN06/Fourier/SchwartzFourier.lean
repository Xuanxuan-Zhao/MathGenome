import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Convolution.Definitions
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Fourier.SchwartzFourierConvention
import Mathlib.Analysis.Fourier.Convolution

/-!
Schwartz calculus on the Euclidean space and Lebesgue measure of AN-06.
Coordinate words encode multi-indices by counting occurrences of each coordinate.
-/

open MeasureTheory
open scoped ContDiff

namespace Specs.AN06.Fourier

noncomputable section

open _root_.ExpandedFA.Fourier (SchwartzIndex coordinateSchwartzSeminorm)

variable {d : ℕ}

/-- The coefficient of coordinate `j` in the multi-index encoded by `a`. -/
def coordinateWordCount {k : ℕ} (a : Fin k → Fin d) (j : Fin d) : ℕ :=
  Fintype.card {i // a i = j}

/-- The value of the coordinate monomial times the mixed coordinate derivative. -/
def coordinateWeightedValue (s : SchwartzIndex d) (f : Euclidean d → ℂ)
    (x : Euclidean d) : ℂ :=
  ((∏ i, x (s.weight i) : ℝ) : ℂ) *
    iteratedFDeriv ℝ s.order f x (fun i => coordinateBasis d (s.directions i))

def schwartzPartialType : Type :=
  ∀ {d : ℕ}, Fin d → Schwartz d →L[ℂ] Schwartz d

def schwartzPartial : schwartzPartialType :=
  fun {d} j => LineDeriv.lineDerivOpCLM ℂ (Schwartz d) (coordinateBasis d j)

def schwartzCoordinateType : Type :=
  ∀ {d : ℕ}, Fin d → Schwartz d →L[ℂ] Schwartz d

def schwartzCoordinate : schwartzCoordinateType :=
  fun {d} j => SchwartzMap.smulLeftCLM ℂ (fun x : Euclidean d => (x j : ℂ))

def schwartzConvolutionType : Type :=
  ∀ {d : ℕ}, Schwartz d →ₗ[ℂ] Schwartz d →L[ℂ] Schwartz d

def schwartzConvolution : schwartzConvolutionType :=
  fun {_} => SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)

def coordinateWordRealizesType : Prop := ∀ (d : ℕ) (α : Fin d → ℕ),
  ∃ (k : ℕ) (a : Fin k → Fin d), ∀ j, coordinateWordCount a j = α j

def coordinateMonomialType : Prop := ∀ {d k : ℕ} (a : Fin k → Fin d) (x : Euclidean d),
  (∏ i, x (a i)) = ∏ j, x j ^ coordinateWordCount a j

def mixedPartialEqOfCountsType : Prop := ∀ {d n : ℕ} (a b : Fin n → Fin d)
    (f : Euclidean d → ℂ), ContDiff ℝ ∞ f →
    (∀ j, coordinateWordCount a j = coordinateWordCount b j) →
    ∀ x, iteratedFDeriv ℝ n f x (fun i => coordinateBasis d (a i)) =
      iteratedFDeriv ℝ n f x (fun i => coordinateBasis d (b i))

def schwartzCharacterizationType : Prop := ∀ {d : ℕ} (f : Euclidean d → ℂ),
  (∃ g : Schwartz d, ⇑g = f) ↔
    ContDiff ℝ ∞ f ∧ ∀ s : SchwartzIndex d, BddAbove (Set.range fun x =>
      ‖coordinateWeightedValue s f x‖)

def coordinateSeminormType : Prop := ∀ {d : ℕ} (s : SchwartzIndex d) (f : Schwartz d),
  coordinateSchwartzSeminorm ℂ s f = ⨆ x, ‖coordinateWeightedValue s f x‖

def coordinateSeminormTopologyType : Prop := ∀ d : ℕ,
  WithSeminorms (coordinateSchwartzSeminorm ℂ (d := d))

/-- The canonical continuous linear equivalence realizes the two integral transforms. -/
def schwartzFourierAutomorphismType : Prop := ∀ d : ℕ,
  (∀ f : Schwartz d, ⇑(schwartzFourier d f) = integralFourier f) ∧
  (∀ g : Schwartz d, ⇑((schwartzFourier d).symm g) = integralFourierInv g)

def schwartzFourierInversionType : Prop := ∀ {d : ℕ} (f : Schwartz d) (x : Euclidean d),
  integralFourierInv (integralFourier f) x = f x ∧
    integralFourier (integralFourierInv f) x = f x

def schwartzFourierSquareType : Prop := ∀ {d : ℕ} (f : Schwartz d) (x : Euclidean d),
  integralFourier (integralFourier f) x = f (-x)

def schwartzPartialApplyType : Prop := ∀ {d : ℕ} (j : Fin d) (f : Schwartz d)
    (x : Euclidean d), schwartzPartial j f x = fderiv ℝ f x (coordinateBasis d j)

def schwartzCoordinateApplyType : Prop := ∀ {d : ℕ} (j : Fin d) (f : Schwartz d)
    (x : Euclidean d), schwartzCoordinate j f x = (x j : ℂ) * f x

def schwartzConvolutionApplyType : Prop := ∀ {d : ℕ} (f g : Schwartz d) (x : Euclidean d),
  schwartzConvolution f g x = Convolution.convolution (⇑f) (⇑g) x

def schwartzConvolutionExistsType : Prop := ∀ {d : ℕ} (f g : Schwartz d) (x : Euclidean d),
  Convolution.convolutionExistsAt (⇑f) (⇑g) x

def schwartzFourierPartialType : Prop := ∀ {d : ℕ} (j : Fin d) (f : Schwartz d)
    (ξ : Euclidean d),
  integralFourier (fun x => fderiv ℝ f x (coordinateBasis d j)) ξ =
    (2 * (Real.pi : ℂ) * Complex.I) * (ξ j : ℂ) * integralFourier f ξ

def schwartzFourierCoordinateType : Prop := ∀ {d : ℕ} (j : Fin d) (f : Schwartz d)
    (ξ : Euclidean d),
  integralFourier (fun x => (x j : ℂ) * f x) ξ =
    -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * fderiv ℝ (integralFourier f) ξ (coordinateBasis d j)

def schwartzFourierConvolutionType : Prop := ∀ {d : ℕ} (f g : Schwartz d) (ξ : Euclidean d),
  integralFourier (Convolution.convolution (⇑f) (⇑g)) ξ =
    integralFourier f ξ * integralFourier g ξ

end

end Specs.AN06.Fourier
