import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C04_VARIATION

open MeasureTheory Set
open scoped ENNReal ContDiff
namespace A056.BVTranslationSpec

/-- The product is already zero off Ω. The identity pairs the two distributions
with arbitrary ambient tests, including those meeting the boundary. -/
def cutoff : Prop :=
  ∀ {n : ℕ} {Ω : Set (E n)}, IsOpen Ω → ∀ {u η : E n → ℝ}, L1Loc Ω u →
    ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
    Integrable (η * u) (euclideanVolume n) ∧
    (∀ x ∉ Ω, (η * u) x = 0) ∧
    (∀ X, IsBVTest univ X →
      IsBVTest Ω (η • X) ∧
      distributionalGradient univ (η * u) X =
        distributionalGradient Ω u (η • X) +
          ∫ x in Ω, u x * fderiv ℝ η x (X x) ∂euclideanVolume n) ∧
    (bvVariation u Ω < ⊤ → ∀ A B : ℝ, 0 < A → 0 ≤ B →
      (∀ x, ‖η x‖ ≤ A) → (∀ x, ‖fderiv ℝ η x‖ ≤ B) →
      bvVariation (η * u) univ ≤ ENNReal.ofReal
        (A * (bvVariation u Ω).toReal +
          B * ∫ x in tsupport η, ‖u x‖ ∂euclideanVolume n))

def translation : Prop :=
  ∀ {n : ℕ} {u : E n → ℝ}, Integrable u (euclideanVolume n) →
    bvVariation u univ < ⊤ → ∀ h : E n,
      (∫ x, ‖u (x + h) - u x‖ ∂euclideanVolume n) ≤
        ‖h‖ * (bvVariation u univ).toReal

end A056.BVTranslationSpec
