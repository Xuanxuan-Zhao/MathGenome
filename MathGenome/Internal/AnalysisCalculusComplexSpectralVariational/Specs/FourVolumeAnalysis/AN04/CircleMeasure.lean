import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_01
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.PositiveHarmonic

noncomputable section
open MeasureTheory ExpandedFA.PartIV.PositiveHarmonic
open scoped Real ENNReal
namespace FourVolumeAnalysis.AN04.CircleMeasureSpec

abbrev circleEquivType := HardySpec.Circle ≃ₜ Circle
def circleEquiv : circleEquivType := AddCircle.homeomorphCircle (by positivity)

abbrev PType := ℂ → Circle → ℝ
def P : PType := circlePoissonKernel

def coe_circleEquiv : Prop :=
  ∀ t, (circleEquiv t : ℂ) = HardySpec.η t

def circleEquiv_real : Prop :=
  ∀ θ : ℝ, circleEquiv θ = Circle.exp θ

def preserving : Prop :=
  MeasurePreserving circleEquiv HardySpec.dm circleHaar

def probability : Prop := IsProbabilityMeasure circleHaar

def integral_comp : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Circle → E),
    (∫ t, f (circleEquiv t) ∂HardySpec.dm) = ∫ ζ, f ζ ∂circleHaar

def integral_angle : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Circle → E),
    (∫ ζ, f ζ ∂circleHaar) = (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, f (Circle.exp θ)

def ae_eq_iff : Prop :=
  ∀ {E : Type} (f g : Circle → E),
    f ∘ circleEquiv =ᵐ[HardySpec.dm] g ∘ circleEquiv ↔ f =ᵐ[circleHaar] g

def norm_comp : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] (p : ℝ≥0∞) (f : Circle → E),
    eLpNorm (f ∘ circleEquiv) p HardySpec.dm = eLpNorm f p circleHaar

def P_pos : Prop :=
  ∀ {z : ℂ}, ‖z‖ < 1 → ∀ η : Circle, 0 < P z η

def integral_P : Prop :=
  ∀ {z : ℂ}, ‖z‖ < 1 → (∫ η, P z η ∂circleHaar) = 1

def integral_P_radial : Prop :=
  ∀ {r : ℝ}, 0 ≤ r → r < 1 → ∀ η : Circle,
    (∫ ζ : Circle, P ((r : ℂ) * ζ) η ∂circleHaar) = 1

end FourVolumeAnalysis.AN04.CircleMeasureSpec
