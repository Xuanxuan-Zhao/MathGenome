import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConvolutionRules

namespace ArithmeticShiftLaws.ConvolutionFormSpec

open CoreSpec ConvolutionRulesSpec

def scalarClass_subset_primePowerConvolutionStatement : Prop :=
  ∀ {F : ℕ → ℂ}, InScalarClass F → InPrimePowerConvolutionClass F

def scalarClass_iff_primePowerConvolutionStatement : Prop :=
  ∀ F : ℕ → ℂ, InScalarClass F ↔ InPrimePowerConvolutionClass F

def scalarClass_iff_generatedConvolutionStatement : Prop :=
  ∀ F : ℕ → ℂ, InScalarClass F ↔ InGeneratedConvolutionClass F

def primePowerConvolution_pointwiseMulStatement : Prop :=
  ∀ {F G : ℕ → ℂ}, InPrimePowerConvolutionClass F → InPrimePowerConvolutionClass G →
    InPrimePowerConvolutionClass (fun n => F n * G n)

end ArithmeticShiftLaws.ConvolutionFormSpec
