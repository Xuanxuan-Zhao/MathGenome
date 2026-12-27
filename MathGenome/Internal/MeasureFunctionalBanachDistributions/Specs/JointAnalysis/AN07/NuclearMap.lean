import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-! AN07-D01-10, Banach map part, also used in AN08-D03-03. -/

noncomputable section
namespace Specs.JointAnalysis.AN07

universe u v w

def IsNuclearRepresentationType :=
  ∀ {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
    (X →L[𝕜] Y) → (ℕ → X →L[𝕜] 𝕜) → (ℕ → Y) → Prop

def IsNuclearRepresentation {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] :
    (X →L[𝕜] Y) → (ℕ → X →L[𝕜] 𝕜) → (ℕ → Y) → Prop :=
  fun T φ y =>
    Summable (fun j => ‖φ j‖ * ‖y j‖) ∧
      ∀ x, HasSum (fun j => φ j x • y j) (T x)

def nuclearCostType :=
  ∀ {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
    (ℕ → X →L[𝕜] 𝕜) → (ℕ → Y) → ℝ

def nuclearCost {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] :
    (ℕ → X →L[𝕜] 𝕜) → (ℕ → Y) → ℝ :=
  fun φ y => ∑' j, ‖φ j‖ * ‖y j‖

def IsNuclearMapType :=
  ∀ {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
    (X →L[𝕜] Y) → Prop

def IsNuclearMap {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] :
    (X →L[𝕜] Y) → Prop :=
  fun T => ∃ φ y, IsNuclearRepresentation T φ y

end Specs.JointAnalysis.AN07
