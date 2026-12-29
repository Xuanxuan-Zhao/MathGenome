import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.UpperDensityLimit
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiableVarifoldTangent

open MeasureTheory Metric
open scoped ENNReal
namespace A056.Varifold.SupportDensitySpec
open DensityLimitSpec

def center : Prop := DensityLimitSpec.single
def weak : Prop := DensityLimitSpec.varying

def support : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m), V.IsIntegral →
    ∀ x : U, x ∈ V.M → ∀ R q A, bound V x.val R q A → 1 ≤ V.theta x.val

/-- Only the open ball must lie in the domain. -/
def ballLower : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m), 1 ≤ m → V.IsIntegral →
    ∀ x : U, x ∈ V.M → ∀ t A : ℝ, 0 < t → ball x.val t ⊆ U →
    ∀ lam : LocalVectorMeasure U (E N), V.HasNegativeFirstVariation lam →
    ∀ H : U → E N, CurvatureSpec.localRepresentation V x.val t lam H →
    let μ := V.weight.restrict {z : U | ‖z.val - x.val‖ < t}
    AEStronglyMeasurable H μ → (∀ᵐ z ∂μ, ‖H z‖ ≤ A) →
    ENNReal.ofReal (Real.exp (-(A*t))) * ω m * ENNReal.ofReal t ^ m ≤ V.ballMass x.val t

end A056.Varifold.SupportDensitySpec
