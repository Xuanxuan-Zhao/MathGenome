import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_11
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_13
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_15

open MeasureTheory ExpandedFA.P1.C04CanonicalMap.Spec
universe u v w z
namespace JointAnalysis.AN08.D02_01
open AN03 AN03.C03_12

theorem bochner_range :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (μ : Measure Ω) (f : Ω → X), Integrable f μ →
    (∀ A, MeasurableSet A →
      μ.withDensityᵥ f A = ∫ ω in A, f ω ∂μ) ∧
    (∀ A, MeasurableSet A →
      (μ.withDensityᵥ f).variation A = ∫⁻ ω in A, ‖f ω‖ₑ ∂μ ∧
      (μ.withDensityᵥ f).variation.real A = ∫ ω in A, ‖f ω‖ ∂μ) ∧
    IsCompact (closure ((μ.withDensityᵥ f) '' {A | MeasurableSet A})) := by
  intro Ω _ X _ _ _ μ f hf
  obtain ⟨hA, _, _, _, hv, hk⟩ :=
    C03_11.density_properties μ f ((D01_02.identification μ f).mpr hf)
  exact ⟨hA, hv, hk⟩

theorem density_unique :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (μ : Measure Ω) (f g : Ω → X),
    Integrable f μ → Integrable g μ → (μ.withDensityᵥ f = μ.withDensityᵥ g ↔ f =ᵐ[μ] g) := by
  intro Ω _ X _ _ _ μ f g hf hg
  exact C03_11.density_eq_iff μ f g ((D01_02.identification μ f).mpr hf)
    ((D01_02.identification μ g).mpr hg)

theorem reflexive_rnp :
  ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X], IsReflexiveValue 𝕜 X →
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    RNP.{v,u} X := C03_13.reflexive_RNP

theorem iso_rnp :
  ∀ {𝕜 : Type w} [RCLike 𝕜] {X : Type v} {Y : Type z}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y], (X ≃L[𝕜] Y) →
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    letI : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
    RNP.{v,u} X ↔ RNP.{z,u} Y := C03_15.rnp_iso

theorem subspace_rnp :
  ∀ {𝕜 : Type w} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (Y : Submodule 𝕜 X) (hc : IsClosed (Y : Set X)),
    letI : CompleteSpace Y := hc.isComplete.completeSpace_coe
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    letI : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
    RNP.{v,u} X → RNP.{v,u} Y := C03_15.rnp_closed

end JointAnalysis.AN08.D02_01
