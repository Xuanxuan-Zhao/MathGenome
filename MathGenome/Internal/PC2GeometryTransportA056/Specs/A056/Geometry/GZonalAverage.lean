import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHarmonicBasis
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSphereSlices
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GRotationDerivatives
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section
open MeasureTheory Polynomial
open scoped InnerProductSpace
namespace A056.Geometry.GZonalAverageSpec

def Solves (n l : ℕ) (P : ℝ[X]) : Prop :=
  (1 - Polynomial.X^2) * derivative (derivative P) -
    C ((n : ℝ) - 1) * Polynomial.X * derivative P + C ((l : ℝ) * (l + n - 2)) * P = 0

def zonal : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ l : ℕ, ∃ Z : ℝ[X],
    Z.natDegree ≤ l ∧ Z.eval 1 = 1 ∧ Solves n l Z ∧
    (∀ P : ℝ[X], Solves n l P → P = C (P.eval 1) * Z) ∧
    (∀ (u : UnitSphere n) (Y : UnitSphere n → ℝ), Y ∈ sphericalHarmonics n l →
      ∀ v : UnitSphere n,
        (∫ g, Y (rotateSphere v g) ∂stabilizerLaw (ℝ ∙ u.val)) =
          Y u * Z.eval ⟪u.val, v.val⟫_ℝ) ∧
    (∀ u v : UnitSphere n,
      (∫ ξ, ((⟪u.val, v.val⟫_ℝ : ℂ) + Complex.I *
        (⟪(ξ.val : E n), v.val⟫_ℝ : ℂ))^l
        ∂(volume : Measure ↥(ℝ ∙ u.val)ᗮ).toSphere) /
          ((volume : Measure ↥(ℝ ∙ u.val)ᗮ).toSphere.real Set.univ : ℂ) =
        Complex.ofReal (Z.eval ⟪u.val, v.val⟫_ℝ)) ∧
    (∀ k : ℕ, l = 2*k → Z.eval 0 =
      (-1 : ℝ)^k * ∏ j ∈ Finset.range k, (2*(j : ℝ)+1) / (n + 2*(j : ℝ) - 1))

end A056.Geometry.GZonalAverageSpec
