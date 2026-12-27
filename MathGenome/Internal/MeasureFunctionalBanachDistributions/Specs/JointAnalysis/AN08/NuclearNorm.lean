import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearMap

noncomputable section
namespace Specs.JointAnalysis.AN08
open AN07 Filter Topology

universe u v w

def nuclearNormType :=
  ∀ {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
    {T : X →L[𝕜] Y // IsNuclearMap T} → ℝ

/-- AN08-D03-03. Only nuclear maps have a nuclear norm. -/
def nuclearNorm {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : {T : X →L[𝕜] Y // IsNuclearMap T}) : ℝ :=
  sInf {c : ℝ | ∃ φ y, IsNuclearRepresentation T.val φ y ∧ c = nuclearCost φ y}

def nuclearSeriesType : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (φ : ℕ → X →L[𝕜] 𝕜) (y : ℕ → Y),
    Summable (fun j => ‖φ j‖ * ‖y j‖) → ∀ (x : X) (z : Y),
      Summable (fun j => ‖φ j x • y j‖) ∧
      (HasSum (fun j => φ j x • y j) z ↔
        Tendsto (fun n => ∑ j ∈ Finset.range n, φ j x • y j) atTop (𝓝 z))

end Specs.JointAnalysis.AN08
