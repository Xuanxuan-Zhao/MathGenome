import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ComplexPrimitive

open MeasureTheory Set Filter Topology
namespace Specs.JointExpansions.AN16

def endpointDecayAtTop : Prop :=
  ∀ {f : ℝ → ℂ} {a : ℝ},
    (∀ b x : ℝ, a < b → b ≤ x → AbsolutelyContinuousOnInterval f b x) →
    IntegrableOn f (Ioi a) → IntegrableOn (deriv f) (Ioi a) →
    Tendsto f atTop (𝓝 0)

def endpointDecayAtBot : Prop :=
  ∀ {f : ℝ → ℂ} {a : ℝ},
    (∀ x b : ℝ, x ≤ b → b < a → AbsolutelyContinuousOnInterval f x b) →
    IntegrableOn f (Iio a) → IntegrableOn (deriv f) (Iio a) →
    Tendsto f atBot (𝓝 0)

def endpointDecay : Prop :=
  ∀ {f : ℝ → ℂ},
    (∀ x y : ℝ, x ≤ y → AbsolutelyContinuousOnInterval f x y) →
    Integrable f → Integrable (deriv f) →
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0)

end Specs.JointExpansions.AN16
