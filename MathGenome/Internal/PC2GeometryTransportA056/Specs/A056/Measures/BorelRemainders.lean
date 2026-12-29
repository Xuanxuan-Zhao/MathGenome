import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.Calculus.FDeriv.Measurable

namespace A056.BorelRemaindersSpec

/-- The ambient representative is arbitrary outside the open domain.
The derivative takes values in the space of linear maps with the operator norm. -/
def borel_derivative : Prop :=
  ∀ {d q : ℕ} {U : Set (E d)} {f : E d → E q}, IsOpen U → LocallyLipschitzOn U f →
    MeasurableSet (U ∩ {x | DifferentiableAt ℝ f x}) ∧ Measurable (fderiv ℝ f)

def exists_borel_remainder_cover : Prop :=
  ∀ {d q : ℕ} {U : Set (E d)} {f : E d → E q}, IsOpen U → LocallyLipschitzOn U f →
    ∀ {ε : ℝ}, 0 < ε → ∃ S : ℕ → Set (E d),
      (∀ n, MeasurableSet (S n)) ∧
      (⋃ n, S n) = U ∩ {x | DifferentiableAt ℝ f x} ∧
      ∀ n, ∀ x ∈ S n, ∀ y ∈ S n,
        ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ ε * ‖y - x‖

end A056.BorelRemaindersSpec
