import MathGenome.Internal.LinearPDE.P201Specs.Common.IntegratedMild

/-! EQ01-C02-07 and EQ01-D02-02. The horizon b : ℝ≥0 is positive in
the results. Integrability of f on [0,b] is a data hypothesis, unchanged
by modifying endpoint values. Only the classical equation tests f pointwise.
The mild formula itself carries no continuity assumption. -/
noncomputable section
open ExpandedFA ExpandedFA.Semigroups
open scoped NNReal

namespace FourVolumes.EQ01.Evolution
open P201.Common
namespace Expected
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X]

abbrev GeneratorType := C0Semigroup 𝕜 X → Unbounded.Operator 𝕜 X X
abbrev GeneratorValue : GeneratorType (𝕜 := 𝕜) (X := X) :=
  IntegratedMild.Generator

abbrev graphNormType := (S : C0Semigroup 𝕜 X) → (IntegratedMild.Generator S).domain → ℝ
abbrev graphNormValue : graphNormType (𝕜 := 𝕜) (X := X) :=
  fun S y => ‖(y : X)‖ + ‖IntegratedMild.Generator S y‖

abbrev mildSolutionType := C0Semigroup 𝕜 X → X → (ℝ → X) → ℝ → X
abbrev mildSolutionValue : mildSolutionType (𝕜 := 𝕜) (X := X) :=
  IntegratedMild.mildSolution

abbrev IsMildSolutionType := C0Semigroup 𝕜 X → ℝ≥0 → X → (ℝ → X) → (ℝ → X) → Prop
abbrev IsMildSolutionValue : IsMildSolutionType (𝕜 := 𝕜) (X := X) :=
  IntegratedMild.IsMildSolution

abbrev IsClassicalSolutionType := C0Semigroup 𝕜 X → ℝ≥0 → X → (ℝ → X) → (ℝ → X) → Prop
abbrev IsClassicalSolutionValue : IsClassicalSolutionType (𝕜 := 𝕜) (X := X) :=
  InhomogeneousEvolutionSpec.IsClassicalSolution

abbrev IsIntegratedSolutionType := C0Semigroup 𝕜 X → ℝ≥0 → X → (ℝ → X) → (ℝ → X) → Prop
abbrev IsIntegratedSolutionValue : IsIntegratedSolutionType (𝕜 := 𝕜) (X := X) :=
  IntegratedMild.IsIntegratedSolution

abbrev GeneratorSignature := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X], GeneratorType (𝕜 := 𝕜) (X := X)

abbrev graphNormSignature := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X], graphNormType (𝕜 := 𝕜) (X := X)

abbrev mildSolutionSignature := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X], mildSolutionType (𝕜 := 𝕜) (X := X)

abbrev IsMildSolutionSignature := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X], IsMildSolutionType (𝕜 := 𝕜) (X := X)

abbrev IsClassicalSolutionSignature := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X], IsClassicalSolutionType (𝕜 := 𝕜) (X := X)

abbrev IsIntegratedSolutionSignature := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X], IsIntegratedSolutionType (𝕜 := 𝕜) (X := X)

end Expected
end FourVolumes.EQ01.Evolution
