import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GraphTrace
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskSobolevData

open MeasureTheory Metric
open scoped ENNReal NNReal InnerProductSpace

namespace A056.Varifold.AllardSpec

/-- The chart uses orthonormal coordinates in P and its normal space, in
units of R about a. Equality of weights gives multiplicity one. -/
def allard : Prop :=
  ∀ {N m : ℕ}, 1 ≤ m → m < N →
    ∃ ε γ : ℝ, ∃ α : ℝ≥0, 0 < ε ∧ 0 < γ ∧ γ < 1 ∧ 0 < α ∧ α < 1 ∧
    ∀ (a : E N) (R : ℝ), 0 < R →
    ∀ (P : G N m) (V : Varifold (ball a R) m) (F : ↥(ball a R) → E N),
    V.IsIntegral → V.HasBoundedMeanCurvature F → a ∈ V.relativeSupport →
    V.ballMass a R ≤ (ω m + ENNReal.ofReal ε) * ENNReal.ofReal R ^ m →
    ENNReal.ofReal R * V.curvatureBound F ≤ ENNReal.ofReal ε →
    V.tilt P a R ≤ ENNReal.ofReal ε →
    V.ambientWeight.restrict (ball a (γ * R)) =
      (H m).restrict (V.relativeSupport ∩ ball a (γ * R)) ∧
    ∃ (D : Disk m) (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
      (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E (N-m)) (u : E m → E (N-m)),
      D.center = 0 ∧ γ < D.radius ∧ u 0 = 0 ∧ D.LocalHolder 1 α u ∧
      V.relativeSupport ∩ ball a (γ * R) =
        (fun y => R • ((I y).val + (J.symm (u y)).val) + a) '' D.domain ∩
          ball a (γ * R)

end A056.Varifold.AllardSpec
