import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearMap

/-! Shared Banach map definitions for AN07-D01-10 and AN08-D03-03. -/

noncomputable section
namespace JointAnalysis.AN07

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- The rank-one series represents T pointwise and has summable norm products. -/
def IsNuclearRepresentation (T : X →L[𝕜] Y) (φ : ℕ → X →L[𝕜] 𝕜) (y : ℕ → Y) : Prop :=
  Specs.JointAnalysis.AN07.IsNuclearRepresentation T φ y

/-- Cost of the given expansion, used on pairs satisfying IsNuclearRepresentation. -/
def nuclearCost (φ : ℕ → X →L[𝕜] 𝕜) (y : ℕ → Y) : ℝ :=
  Specs.JointAnalysis.AN07.nuclearCost φ y

/-- A bounded operator is nuclear if it admits a nuclear representation. -/
def IsNuclearMap (T : X →L[𝕜] Y) : Prop :=
  ∃ φ y, IsNuclearRepresentation T φ y

end JointAnalysis.AN07
