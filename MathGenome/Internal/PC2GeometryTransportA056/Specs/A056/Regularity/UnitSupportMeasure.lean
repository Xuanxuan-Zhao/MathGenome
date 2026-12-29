import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TiltData

open MeasureTheory Metric
open scoped ENNReal Topology
namespace A056.Varifold.UnitSupportSpec

def supportNull : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m), 1 ≤ m → V.IsIntegral →
    ∀ Hfield : U → E N, V.HasBoundedMeanCurvature Hfield →
    ∀ A ⊆ V.relativeSupport, V.ambientWeight A = 0 → H m A = 0

def unit : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m), 1 ≤ m → V.IsIntegral →
    ∀ Hfield : U → E N, V.HasBoundedMeanCurvature Hfield →
    ∀ (a : E N) (R : ℝ) (C : ℝ≥0∞), C < 2 * ω m →
    (∀ x ∈ V.relativeSupport ∩ ball a R, ∀ᶠ r : ℝ in 𝓝[>] 0,
      V.ballMass x r ≤ C * ENNReal.ofReal r ^ m) →
    V.ambientWeight.restrict (ball a R) = (H m).restrict (V.relativeSupport ∩ ball a R) ∧
    ∀ M θ T, V.Represents M θ T →
      ∀ᵐ x ∂V.weight, x.val ∈ ball a R → θ x = 1

end A056.Varifold.UnitSupportSpec
