import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiableVarifoldData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GrassmannPush

open MeasureTheory
open scoped ENNReal
namespace A056.VarifoldSpec

/-- Includes dimension zero for factors in Chapter 9. -/
def tangents : Prop :=
  ∀ {N m : ℕ} {M : Set (E N)}, m ≤ N → NullMeasurableSet M (H m) →
    CountablyRectifiable m M → ∃ T : E N → G N m, Measurable T ∧ HasChartTangents M T

def overlap : Prop :=
  ∀ {N m : ℕ} {M L : Set (E N)} {T R : E N → G N m},
    CountablyRectifiable m M → CountablyRectifiable m L →
    HasChartTangents M T → HasChartTangents L R →
    ∀ᵐ x ∂H m, x ∈ M ∩ L → T x = R x

def realization : Prop :=
  ∀ {N m : ℕ} {U M : Set (E N)} {θ : U → ℝ} {T : E N → G N m},
    IsOpen U → m ≤ N → M ⊆ U → NullMeasurableSet M (H m) →
    CountablyRectifiable m M → HasChartTangents M T →
    AEMeasurable θ (surfaceMeasure U m M) →
    (∀ᵐ x ∂surfaceMeasure U m M, 0 < θ x) →
    IsLocallyFiniteMeasure (surfaceWeight m M θ) →
    ∃ V : Varifold U m, V.Represents M θ T

def representation : Prop :=
  ∀ {N m : ℕ} {U M : Set (E N)} {θ : U → ℝ} {T : E N → G N m}
    {V : Varifold U m}, V.Represents M θ T →
    V.weight = surfaceWeight m M θ ∧
    (∀ φ : GrassmannBundle U m → ℝ≥0∞, Measurable φ →
      (∫⁻ z, φ z ∂V.val) =
        ∫⁻ x, φ (x, T x.val) * ENNReal.ofReal (θ x) ∂surfaceMeasure U m M) ∧
    (∀ R : E N → G N m, HasChartTangents M R → V.val = tangentGraphMeasure M θ R) ∧
    ((∀ᵐ x ∂surfaceMeasure U m M, ∃ k : ℕ, θ x = (k : ℝ)) → V.IsIntegral)

def bundle : Prop :=
  GrassmannPushSpec.weight_radon ∧ GrassmannPushSpec.push_radon ∧ GrassmannPushSpec.push_test

end A056.VarifoldSpec
