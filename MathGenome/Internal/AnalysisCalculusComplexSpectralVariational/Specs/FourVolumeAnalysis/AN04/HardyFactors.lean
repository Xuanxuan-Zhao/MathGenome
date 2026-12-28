import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CircleMeasure
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.HardyFactorization
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.HardyLogModulus

noncomputable section
open MeasureTheory ExpandedFA.PartIV ExpandedFA.PartIV.PositiveHarmonic
namespace FourVolumeAnalysis.AN04.HardyFactorsSpec

abbrev KType := ℂ → Circle → ℂ
def K : KType := fun z ζ => ((ζ : ℂ) + z) / ((ζ : ℂ) - z)

abbrev outerType := (HardySpec.Circle → ℝ) → ℂ → ℂ
def outer : outerType := fun h z => Complex.exp (HardyLogModulus.logarithmicIntegral h z)

abbrev outerOfType := (HardySpec.Disk → ℂ) → ℂ → ℂ
def outerOf : outerOfType := fun f => outer (fun t => Real.log ‖HardySpec.star f t‖)

abbrev singularType := Measure Circle → ℂ → ℂ
def singular : singularType := fun σ => HardyFactorization.singularFactor σ 1

abbrev SingularMeasureType := Measure Circle → Prop
def SingularMeasure : SingularMeasureType := fun σ => IsFiniteMeasure σ ∧ σ ⟂ₘ circleHaar

def K_angle : Prop := ∀ z t, K z (CircleMeasureSpec.circleEquiv t) =
  (HardySpec.η t + z) / (HardySpec.η t - z)

def outer_formula : Prop := ∀ h z, outer h z =
  Complex.exp (∫ t, K z (CircleMeasureSpec.circleEquiv t) * (h t : ℂ) ∂HardySpec.dm)

def singular_formula : Prop := ∀ σ z, singular σ z =
  Complex.exp (-(∫ ζ, K z ζ ∂σ))

def outer_properties : Prop := ∀ h, Integrable h HardySpec.dm →
  DifferentiableOn ℂ (outer h) HardySpec.disk ∧
  (∃ a : ℝ, 0 < a ∧ outer h 0 = (a : ℂ)) ∧
  ∀ z : ℂ, ‖z‖ < 1 → outer h z ≠ 0 ∧
    Real.log ‖outer h z‖ =
      ∫ t, CircleMeasureSpec.P z (CircleMeasureSpec.circleEquiv t) * h t ∂HardySpec.dm

def singular_properties : Prop := ∀ σ, IsFiniteMeasure σ →
  DifferentiableOn ℂ (singular σ) HardySpec.disk ∧
  (∃ a : ℝ, 0 < a ∧ singular σ 0 = (a : ℂ)) ∧
  ∀ z : ℂ, ‖z‖ < 1 → singular σ z ≠ 0 ∧ ‖singular σ z‖ ≤ 1 ∧
    Real.log ‖singular σ z‖ = -(∫ ζ, CircleMeasureSpec.P z ζ ∂σ)

end FourVolumeAnalysis.AN04.HardyFactorsSpec
