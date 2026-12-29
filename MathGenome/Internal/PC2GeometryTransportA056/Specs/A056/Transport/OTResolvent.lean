import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFenchel

noncomputable section
open scoped RealInnerProductSpace
namespace A056.OTPotential

def quadraticPotential {V : Type} [NormedAddCommGroup V]
    (a b : ℝ) (u : V → EReal) (w : V) : EReal :=
  ((a / 2 * ‖w‖ ^ 2 : ℝ) : EReal) + (b : EReal) * u w

namespace ResolventSpec

def interpolation : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {u : E d → EReal}, ProperConvex u →
    LowerSemicontinuous u → (∃ x y, y ∈ subdifferential u x) →
    ∀ {t : ℝ}, 0 < t → t < 1 →
    ∃ S T : E d → E d,
      (∀ z, (1-t) • S z + t • T z = z) ∧
      (∀ z, T z = t⁻¹ • (z - (1-t) • S z) ∧ T z ∈ subdifferential u (S z)) ∧
      (∀ x y, y ∈ subdifferential u x →
        S ((1-t) • x + t • y) = x ∧ T ((1-t) • x + t • y) = y) ∧
      (∀ z w, w ≠ S z →
        quadraticPotential (1-t) t u (S z) - (⟪z, S z⟫ : EReal) <
        quadraticPotential (1-t) t u w - (⟪z, w⟫ : EReal)) ∧
      (∀ z w, w ≠ T z →
        quadraticPotential t (1-t) (conjugate u) (T z) - (⟪z, T z⟫ : EReal) <
        quadraticPotential t (1-t) (conjugate u) w - (⟪z, w⟫ : EReal)) ∧
      (∀ z, HasGradientAt (conjugate (quadraticPotential (1-t) t u)) (S z) z) ∧
      (∀ z, HasGradientAt (conjugate (quadraticPotential t (1-t) (conjugate u))) (T z) z) ∧
      LipschitzWith (Real.toNNReal (1 / (1-t))) S ∧
      LipschitzWith (Real.toNNReal (1 / t)) T

end ResolventSpec
end A056.OTPotential
