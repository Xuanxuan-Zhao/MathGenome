import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_11
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_13
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_15

open MeasureTheory ExpandedFA.P1.C04CanonicalMap.Spec
universe u v w z
namespace Specs.JointAnalysis.AN08.D02_01
open AN03.C03_12

def bochner_range : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (μ : Measure Ω) (f : Ω → X), Integrable f μ →
    (∀ A, MeasurableSet A →
      μ.withDensityᵥ f A = ∫ ω in A, f ω ∂μ) ∧
    (∀ A, MeasurableSet A →
      (μ.withDensityᵥ f).variation A = ∫⁻ ω in A, ‖f ω‖ₑ ∂μ ∧
      (μ.withDensityᵥ f).variation.real A = ∫ ω in A, ‖f ω‖ ∂μ) ∧
    IsCompact (closure ((μ.withDensityᵥ f) '' {A | MeasurableSet A}))

def density_unique : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (μ : Measure Ω) (f g : Ω → X),
    Integrable f μ → Integrable g μ → (μ.withDensityᵥ f = μ.withDensityᵥ g ↔ f =ᵐ[μ] g)

def reflexive_rnp : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X], IsReflexiveValue 𝕜 X →
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    RNPValue.{v,u} X

def iso_rnp : Prop :=
  ∀ {𝕜 : Type w} [RCLike 𝕜] {X : Type v} {Y : Type z}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y], (X ≃L[𝕜] Y) →
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    letI : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
    RNPValue.{v,u} X ↔ RNPValue.{z,u} Y

def subspace_rnp : Prop :=
  ∀ {𝕜 : Type w} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (Y : Submodule 𝕜 X) (hc : IsClosed (Y : Set X)),
    letI : CompleteSpace Y := hc.isComplete.completeSpace_coe
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    letI : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
    RNPValue.{v,u} X → RNPValue.{v,u} Y

end Specs.JointAnalysis.AN08.D02_01
