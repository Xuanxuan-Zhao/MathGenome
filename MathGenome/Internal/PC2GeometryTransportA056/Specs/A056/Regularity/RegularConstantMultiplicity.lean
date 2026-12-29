import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_ALLARD

open MeasureTheory Metric
open scoped ENNReal NNReal InnerProductSpace

namespace A056.Varifold.RegularConstantMultiplicitySpec

/-- On any open subdomain W of constant positive multiplicity, the support
has a relatively open dense full-weight subset covered by graphical balls. -/
def regular : Prop :=
  ∀ {N m : ℕ}, 1 ≤ m → m < N →
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧
    ∀ {U : Set (E N)} (V : Varifold U m) (F : U → E N),
    V.HasGeneralizedMeanCurvature F →
    (∀ x : U, ∃ C : ℝ, ∃ r : ℝ, 0 < r ∧
      ∀ᵐ y ∂V.weight, y.val ∈ ball x.val r → ‖F y‖ ≤ C) →
    ∀ (M : Set (E N)) (θ : U → ℝ) (T : E N → G N m), V.Represents M θ T →
    (∀ᵐ x ∂surfaceMeasure U m M, ∃ k : ℕ, θ x = (k : ℝ)) →
    ∀ (W : Set (E N)), IsOpen W → W ⊆ U →
    ∀ q : ℕ, 1 ≤ q →
    (∀ᵐ x ∂surfaceMeasure U m M, x.val ∈ W → θ x = (q : ℝ)) →
    ∃ O : Set (E N), IsOpen O ∧ O ⊆ W ∧ V.ambientWeight (W \ O) = 0 ∧
      V.relativeSupport ∩ W ⊆ closure (V.relativeSupport ∩ O) ∧
      ∀ x ∈ V.relativeSupport ∩ O,
      ∃ (a : E N) (R γ : ℝ), 0 < R ∧ 0 < γ ∧ γ < 1 ∧
        x ∈ ball a (γ * R) ∧ ball a (γ * R) ⊆ O ∧
        V.ambientWeight.restrict (ball a (γ * R)) =
          (q : ℝ≥0∞) • (H m).restrict (V.relativeSupport ∩ ball a (γ * R)) ∧
        ∃ (P : G N m) (D : Disk m) (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
          (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E (N-m)) (u : E m → E (N-m)),
          D.center = 0 ∧ γ < D.radius ∧ u 0 = 0 ∧ D.LocalHolder 1 α u ∧
          V.relativeSupport ∩ ball a (γ * R) =
            (fun y => R • ((I y).val + (J.symm (u y)).val) + a) '' D.domain ∩
              ball a (γ * R)

end A056.Varifold.RegularConstantMultiplicitySpec
